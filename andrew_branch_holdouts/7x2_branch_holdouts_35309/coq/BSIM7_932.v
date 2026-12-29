(* BSIM7_932.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004691 ops=1591517 p=12 *)
Lemma bsim_932_00 : halts (TM_from_str "1RB---_0LC1LD_1LF0LD_0LE1LB_1LB0RG_1RE0RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1591533). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004691 ops=1591517 p=12 *)
Lemma bsim_932_01 : halts (TM_from_str "1RB---_0LC1LD_1LF0LD_0LE1LB_1LB0RG_1RE1RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1591533). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969583979 ops=1591533 p=12 *)
Lemma bsim_932_02 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF1LE_0LC1LD_1LG0LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1591549). vm_cast_no_check (eq_refl (Some true)). Qed.
