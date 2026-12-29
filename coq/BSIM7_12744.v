(* BSIM7_12744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137098747136 ops=36152207 p=12 *)
Lemma bsim_12744_00 : halts (TM_from_str "1RB1LE_1RC0LC_1LD0LD_1RF0RA_1LA0LG_1LB1RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36152223). vm_cast_no_check (eq_refl (Some true)). Qed.
