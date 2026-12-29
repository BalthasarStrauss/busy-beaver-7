(* BSIM7_507.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11885276100 ops=954141 p=9 *)
Lemma bsim_507_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11142395683 ops=954141 p=9 *)
Lemma bsim_507_01 : halts (TM_from_str "1RB0RF_1LC0LE_0LE1LD_1LC0LD_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11885276099 ops=954141 p=9 *)
Lemma bsim_507_02 : halts (TM_from_str "1RB0RF_1LC0LE_0LE1LD_1LC0LD_1LF1LG_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.
