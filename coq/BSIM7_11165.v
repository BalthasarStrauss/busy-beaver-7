(* BSIM7_11165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117092558754525 ops=44510611 p=12 *)
Lemma bsim_11165_00 : halts (TM_from_str "1RB0RC_1LC0RF_1LE0RD_1RA0RB_0LD1LG_1RA0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44510627). vm_cast_no_check (eq_refl (Some true)). Qed.
