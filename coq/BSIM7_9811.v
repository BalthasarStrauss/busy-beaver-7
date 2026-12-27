(* BSIM7_9811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115619731088 ops=43016468 p=8 *)
Lemma bsim_9811_00 : halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_---0LE_1LG1LF_0LE1LE_0LA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43016484). vm_cast_no_check (eq_refl (Some true)). Qed.
