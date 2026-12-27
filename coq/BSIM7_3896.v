(* BSIM7_3896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46385747725984 ops=20781714 p=8 *)
Lemma bsim_3896_00 : halts (TM_from_str "1RB1LF_1RC0RC_1LD1RB_1LG0LE_---0RF_0LC0LB_0LA1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20781730). vm_cast_no_check (eq_refl (Some true)). Qed.
