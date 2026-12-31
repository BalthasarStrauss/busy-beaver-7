(* BSIM7_16351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18105849780428 ops=21491137 p=12 *)
Lemma bsim_16351_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_0RE0LB_0LG1LB_1RA0LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21491153). vm_cast_no_check (eq_refl (Some true)). Qed.
