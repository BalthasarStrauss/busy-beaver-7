(* BSIM7_588.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119547459975 ops=54199074 p=12 *)
Lemma bsim_588_00 : halts (TM_from_str "1RB1RG_0RC0RE_1LC0LD_1RA1LA_1LF1RE_---0LA_0LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54199090). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=328959677882 ops=54280545 p=12 *)
Lemma bsim_588_01 : halts (TM_from_str "1RB1LF_1RC1LG_1LD1RE_1LB1LD_0RF0RA_0LA0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54280561). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=274148028094 ops=54280545 p=12 *)
Lemma bsim_588_02 : halts (TM_from_str "1RB1LF_1RC1LG_1LD1RE_1LB1LD_0RF0RA_0LA0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54280561). vm_cast_no_check (eq_refl (Some true)). Qed.
