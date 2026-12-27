(* BSIM7_8936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737698080076 ops=41104499 p=8 *)
Lemma bsim_8936_00 : halts (TM_from_str "1RB1RB_1RC0RA_1LD0RB_0RB1LE_1LF1LC_0LD1LG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41104515). vm_cast_no_check (eq_refl (Some true)). Qed.
