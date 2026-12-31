/-
# Sound all-source resource-root certificates

**`rpu14ResourceRoot_sound`** proves the fixed resource-root schema sound
for the exact original source checker, independent peak checker and literal
compiler. The resulting witness includes both selected signature lookups,
actual final entry, full self/untied-wrapper sizes, and the derived numeric
grade/coefficient inequalities. Every source field is authenticated before
any conditional graph premise is used.

Not proved here. The concrete finite union, canonical resource certificate,
all-source runtime admission and fresh diagonal are separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertResourceRule
import TreeCalculus.ReflPolyUniformCertCheckSound
import TreeCalculus.ReflPolyUniformCertPeakCheckSound
import TreeCalculus.ReflPolyUniformCertProgramSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PolyStats_typed (p : RptPoly) (a b : Tree)
    (h : rpu14PolyStatsGraph (rpu14PolyCode p) (rpu14StatsPair a b)) :
    a=num p.deg ∧ b=num p.coef := by
  obtain ⟨q,hq,ha,hb⟩ := rpu14PolyStats_fields h
  have he := rpu14Codec_injective _ _ rpu14PolyDecode_code hq
  subst q
  exact ⟨ha,hb⟩

theorem rpu14ProgramStats_typed (P : List FO) (a b : Tree)
    (h : rpu14ProgramStatsGraph (rpu14ProgramCode P) (rpu14StatsPair a b)) :
    a=num P.length ∧ b=num (rptVmax P) := by
  obtain ⟨Q,hQ,ha,hb⟩ := rpu14ProgramStats_fields h
  have he := rpu14Codec_injective _ _ rpu14ProgramDecode_code hQ
  subst Q
  exact ⟨ha,hb⟩

theorem rpu14ResourceRoot_sound (S : Tree → Prop)
    (hdefs : ∀ t, S (rpu14Claim 44 [t] (stem leaf)) ↔ ∃ ds, t=rpu14DefsCode ds)
    (hnum : ∀ t, S (rpu14Claim 40 [t] (stem leaf)) ↔ ∃ n, t=num n)
    (hcheck : ∀ ds out, S (rpu14Claim 53 [ds] out) ↔ rpu14CheckGraph ds out)
    (hpeak : ∀ ds out, S (rpu14Claim 63 [ds] out) ↔ rpu14PeakCheckGraph ds out)
    (hlookup : ∀ ts i out, S (rpu14Claim 18 [ts,i] out) ↔ Rpu14Lookup ts i out)
    (hentry : ∀ ds i out, S (rpu14Claim 78 [ds,i] out) ↔ rpu14EntryGraph ds i out)
    (hprogram : ∀ ds out, S (rpu14Claim 76 [ds] out) ↔ rpu14ProgramGraph ds out)
    (hself : ∀ code out, S (rpu14Claim 77 [code] out) ↔ rpu14SelfGraph code out)
    (homega : ∀ code out, S (rpu14Claim 79 [code] out) ↔ rpu14OmegaGraph code out)
    (hpoly : ∀ code out, S (rpu14Claim 81 [code] out) ↔ rpu14PolyStatsGraph code out)
    (hsize : ∀ t out, S (rpu14Claim 80 [t] out) ↔ out=num t.size)
    (hprog : ∀ code out, S (rpu14Claim 83 [code] out) ↔ rpu14ProgramStatsGraph code out)
    (hnumber : ∀ env e out, S (rpu14Claim 84 [env,e] out) ↔ rpu14NumberGraph env e out)
    (hle : ∀ a b, S (rpu14Claim 4 [a,b] (stem leaf)) ↔ rpu14ArithLe a b=stem leaf)
    (hroot : ∀ ds f d C F, S (rpu14Claim 35 [ds,f,d,C,F] (stem leaf)) ↔ rpu14RootResource ds f d C F) :
    rpu14ResourceRootRule.Sound S := by
  intro ρ hp
  obtain ⟨ds,hds⟩ := (hdefs _).mp (rpu14Well_premise hp 44 (.var 0) (by simp [rpu14ResourceRootRule]))
  obtain ⟨f,hf⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 1) (by simp [rpu14ResourceRootRule]))
  obtain ⟨d,hd⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 2) (by simp [rpu14ResourceRootRule]))
  obtain ⟨C,hC⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 3) (by simp [rpu14ResourceRootRule]))
  simp only [Rpu14Pattern.value] at hds hf hd hC
  have hc := rpu14Claim_premise hp 53 [.var 0] (.var 5) (by simp [rpu14ResourceRootRule])
  have hpc := rpu14Claim_premise hp 63 [.var 0] (.var 6) (by simp [rpu14ResourceRootRule])
  have hsl := rpu14Claim_premise hp 18 [.var 5,.var 1] (rpu14PatternFrame [.var 7,.var 8,.var 9]) (by simp [rpu14ResourceRootRule])
  have hpl := rpu14Claim_premise hp 18 [.var 6,.var 1] (rpu14PatternFrame [.var 10,.var 11]) (by simp [rpu14ResourceRootRule])
  have he := rpu14Claim_premise hp 78 [.var 0,.var 1] (.var 4) (by simp [rpu14ResourceRootRule])
  have hpr := rpu14Claim_premise hp 76 [.var 0] (.var 12) (by simp [rpu14ResourceRootRule])
  have hse := rpu14Claim_premise hp 77 [.var 12] (.var 13) (by simp [rpu14ResourceRootRule])
  have hom := rpu14Claim_premise hp 79 [.var 12] (.var 14) (by simp [rpu14ResourceRootRule])
  have hst := rpu14Claim_premise hp 81 [.var 7] (rpu14PStatsPair (.var 15) (.var 16)) (by simp [rpu14ResourceRootRule])
  have hsz := rpu14Claim_premise hp 81 [.var 8] (rpu14PStatsPair (.var 17) (.var 18)) (by simp [rpu14ResourceRootRule])
  have hpn := rpu14Claim_premise hp 81 [.var 10] (rpu14PStatsPair (.var 19) (.var 20)) (by simp [rpu14ResourceRootRule])
  have hss := rpu14Claim_premise hp 80 [.var 13] (.var 21) (by simp [rpu14ResourceRootRule])
  have hos := rpu14Claim_premise hp 80 [.var 14] (.var 22) (by simp [rpu14ResourceRootRule])
  have hps := rpu14Claim_premise hp 83 [.var 12] (rpu14PStatsPair (.var 23) (.var 24)) (by simp [rpu14ResourceRootRule])
  have hg := rpu14Claim_premise hp 84 [rpu14RootEnvPattern,rpu14PatternLiteral rpu14ResourceGradeExpr.code] (.var 25) (by simp [rpu14ResourceRootRule])
  have hco := rpu14Claim_premise hp 84 [rpu14RootEnvPattern,rpu14PatternLiteral rpu14ResourceCoefficientExpr.code] (.var 26) (by simp [rpu14ResourceRootRule])
  have hgd := rpu14Claim_premise hp 4 [.var 25,.var 2] (.stem .leaf) (by simp [rpu14ResourceRootRule])
  have hcC := rpu14Claim_premise hp 4 [.var 26,.var 3] (.stem .leaf) (by simp [rpu14ResourceRootRule])
  simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,rpu14PatternFrame_value,
    rpu14PStatsPair_value,rpu14PatternLiteral_value] at hc hpc hsl hpl he hpr hse hom hst hsz hpn hss hos hps hg hco hgd hcC
  obtain ⟨ss,hchecked,hsscode⟩ := (hcheck _ _).mp hc ds hds
  obtain ⟨ps,hpeaked,hpscode⟩ := (hpeak _ _).mp hpc ds hds
  have hsle := (hlookup _ _ _).mp hsl
  have hple := (hlookup _ _ _).mp hpl
  rw [hsscode,hf] at hsle
  rw [hpscode,hf] at hple
  obtain ⟨σ,hσ,hσcode⟩ := rpu14Lookup_encoded rpu14SigCode ss f _ hsle
  obtain ⟨p,hp',hpcode⟩ := rpu14Lookup_encoded rpu14PeakCode ps f _ hple
  obtain ⟨hstcode,hszcode,hσc⟩ := rpu14SigCode_fields hσcode
  obtain ⟨hpncode,hpcsafe⟩ := rpu14PeakCode_fields hpcode
  have hF := (hentry _ _ _).mp he ds f hds hf
  have hP := (hprogram _ _).mp hpr ds hds
  have hselfcode := (hself _ _).mp hse (rptProg ds) hP
  have homegacode := (homega _ _).mp hom (rptProg ds) hP
  have hstg := (hpoly _ _).mp hst
  have hszg := (hpoly _ _).mp hsz
  have hpng := (hpoly _ _).mp hpn
  rw [hstcode] at hstg
  rw [hszcode] at hszg
  rw [hpncode] at hpng
  obtain ⟨hstdeg,hstcoef⟩ := rpu14PolyStats_typed σ.st _ _ hstg
  obtain ⟨hszdeg,hszcoef⟩ := rpu14PolyStats_typed σ.sz _ _ hszg
  obtain ⟨hpndeg,hpncoef⟩ := rpu14PolyStats_typed p.normal _ _ hpng
  have hselfsize := (hsize _ _).mp hss
  have homegasize := (hsize _ _).mp hos
  rw [hselfcode] at hselfsize
  rw [homegacode] at homegasize
  have hpsg := (hprog _ _).mp hps
  rw [hP] at hpsg
  obtain ⟨hPlen,hPmax⟩ := rpu14ProgramStats_typed (rptProg ds) _ _ hpsg
  have henv : rpu14RootEnvPattern.value ρ=rpu14VectorCode (rpu14ResourceNumbers (rptProg ds) σ p) := by
    simp only [rpu14RootEnvPattern,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    rw [hstdeg,hstcoef,hszdeg,hszcoef,hσc,hpndeg,hpncoef,hpcsafe,hselfsize,homegasize,hPlen,hPmax]
    rfl
  have hgg := (hnumber _ _ _).mp hg
  have hcg := (hnumber _ _ _).mp hco
  rw [henv] at hgg hcg
  have hGrade := (rpu14NumberGraph_code _ _ _).mp hgg
  have hCoefficient := (rpu14NumberGraph_code _ _ _).mp hcg
  rw [rpu14ResourceGrade_formula] at hGrade
  rw [rpu14ResourceCoefficient_formula] at hCoefficient
  have hgradeLe := (hle _ _).mp hgd
  have hcoefLe := (hle _ _).mp hcC
  rw [hGrade,hd,rpu14ArithLe_num] at hgradeLe
  rw [hCoefficient,hC,rpu14ArithLe_num] at hcoefLe
  change S (rpu14Claim 35 [ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] (stem leaf))
  apply (hroot _ _ _ _ _).mpr
  exact ⟨⟨ds,f,d,C,ss,ps,σ,p⟩,hds,hf,hd,hC,hF,hchecked,hpeaked,hσ,hp',
    rpu14Resource_from_bounds hgradeLe hcoefLe⟩

end Tree
end TreeCalculus
