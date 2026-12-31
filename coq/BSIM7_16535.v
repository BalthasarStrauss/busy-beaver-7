(* BSIM7_16535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4351321934610 ops=22223563 p=8 *)
Lemma bsim_16535_00 : halts (TM_from_str "1RB1LE_1RC1RB_0LD0RB_0LA1LD_0LG1LF_1LD0LE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22223579). vm_cast_no_check (eq_refl (Some true)). Qed.
