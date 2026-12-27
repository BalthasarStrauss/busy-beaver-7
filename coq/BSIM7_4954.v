(* BSIM7_4954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87764337473659 ops=31499614 p=12 *)
Lemma bsim_4954_00 : halts (TM_from_str "1RB1LE_1RC0RF_1LD0RG_1LA0LE_0LC1LD_1RB0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31499630). vm_cast_no_check (eq_refl (Some true)). Qed.
