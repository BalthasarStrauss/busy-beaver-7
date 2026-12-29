(* BSIM7_506.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11885276101 ops=954141 p=9 *)
Lemma bsim_506_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11885276098 ops=954141 p=9 *)
Lemma bsim_506_01 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11885276099 ops=954141 p=9 *)
Lemma bsim_506_02 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.
