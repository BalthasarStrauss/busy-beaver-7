(* BSIM7_458.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41268651222 ops=840745 p=12 *)
Lemma bsim_458_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651222 ops=840745 p=12 *)
Lemma bsim_458_01 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651194 ops=840745 p=12 *)
Lemma bsim_458_02 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.
