(* BSIM7_9986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56140028599498 ops=43734344 p=8 *)
Lemma bsim_9986_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD1RD_0RG1LE_1LA0LF_0LB1LD_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43734360). vm_cast_no_check (eq_refl (Some true)). Qed.
