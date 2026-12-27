(* BSIM7_9491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35266611390811 ops=42571491 p=12 *)
Lemma bsim_9491_00 : halts (TM_from_str "1RB1RD_0LC1LF_1LD1LB_1RE0RA_0LF1LA_0LG1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42571507). vm_cast_no_check (eq_refl (Some true)). Qed.
