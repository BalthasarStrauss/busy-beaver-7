(* BSIM7_1086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7825970257992 ops=20462777 p=12 *)
Lemma bsim_1086_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1LF1RE_1LD0RF_0RG0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
