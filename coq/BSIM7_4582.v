(* BSIM7_4582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115628326460579 ops=29039020 p=12 *)
Lemma bsim_4582_00 : halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0LF_1RB0LA_0LG1LB_1LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29039036). vm_cast_no_check (eq_refl (Some true)). Qed.
