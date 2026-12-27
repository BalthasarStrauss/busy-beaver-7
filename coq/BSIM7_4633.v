(* BSIM7_4633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50412974692460 ops=20882822 p=12 *)
Lemma bsim_4633_00 : halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RA1LE_0LF0RC_---0LG_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20882838). vm_cast_no_check (eq_refl (Some true)). Qed.
