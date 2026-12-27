(* BSIM7_8192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=268391037257 ops=38324440 p=8 *)
Lemma bsim_8192_00 : halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---1LF_1LG0RE_0RB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38324456). vm_cast_no_check (eq_refl (Some true)). Qed.
