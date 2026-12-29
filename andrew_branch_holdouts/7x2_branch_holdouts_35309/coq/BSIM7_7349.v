(* BSIM7_7349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4269041783181268 ops=281822135 p=12 *)
Lemma bsim_7349_00 : halts (TM_from_str "1RB---_0RC0RA_1LD0RB_0RE1RD_1LF1RC_0LG0LF_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 281822151). vm_cast_no_check (eq_refl (Some true)). Qed.
