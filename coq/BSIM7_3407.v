(* BSIM7_3407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509440034396 ops=38988283 p=6 *)
Lemma bsim_3407_00 : halts (TM_from_str "1RB0LD_1RC0LC_1LA0RE_1LF0RC_1RD---_0RF0LG_1LB1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38988299). vm_cast_no_check (eq_refl (Some true)). Qed.
