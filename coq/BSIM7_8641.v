(* BSIM7_8641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29432853650 ops=36913456 p=4 *)
Lemma bsim_8641_00 : halts (TM_from_str "1RB1RB_1RC0RB_1LD0RA_1LG0LE_1LF0LB_1RC1LD_---1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36913472). vm_cast_no_check (eq_refl (Some true)). Qed.
