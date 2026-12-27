(* BSIM7_8640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83755833879 ops=36729784 p=12 *)
Lemma bsim_8640_00 : halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1RA0LE_0RD0LF_1LC0LE_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36729800). vm_cast_no_check (eq_refl (Some true)). Qed.
