(* BSIM7_3078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134690214248932 ops=36816634 p=8 *)
Lemma bsim_3078_00 : halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE0LA_1RC1LF_0LG---_1LE0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36816650). vm_cast_no_check (eq_refl (Some true)). Qed.
