(* BSIM7_1955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29787502133375 ops=28231959 p=12 *)
Lemma bsim_1955_00 : halts (TM_from_str "1RB1RA_1RC0RA_0LD1LG_0LF1LE_0LG1LC_0LE---_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28231975). vm_cast_no_check (eq_refl (Some true)). Qed.
