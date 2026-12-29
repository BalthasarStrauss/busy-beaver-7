(* BSIM7_11823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17943717472 ops=27361077 p=8 *)
Lemma bsim_11823_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_1LC0LE_0RA1LF_1RG0LB_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27361093). vm_cast_no_check (eq_refl (Some true)). Qed.
