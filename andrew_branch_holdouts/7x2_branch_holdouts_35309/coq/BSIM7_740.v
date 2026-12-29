(* BSIM7_740.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902675978 ops=1507566 p=12 *)
Lemma bsim_740_00 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1RA0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675959 ops=1507566 p=12 *)
Lemma bsim_740_01 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1RA0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675959 ops=1507566 p=12 *)
Lemma bsim_740_02 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1RG0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.
