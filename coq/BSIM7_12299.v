(* BSIM7_12299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75059951846678 ops=25942125 p=9 *)
Lemma bsim_12299_00 : halts (TM_from_str "1RB0RB_0RC0RG_0LD---_1LE1RA_0LF1LD_1LG0LA_1RB1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25942141). vm_cast_no_check (eq_refl (Some true)). Qed.
