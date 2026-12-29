(* BSIM7_14119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17187663165296 ops=23900716 p=6 *)
Lemma bsim_14119_00 : halts (TM_from_str "1RB---_1RC0RA_1LD1LE_0LF0LC_0LD0RE_1RG1LF_0RB0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23900732). vm_cast_no_check (eq_refl (Some true)). Qed.
