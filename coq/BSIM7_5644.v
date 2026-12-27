(* BSIM7_5644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76405585055395 ops=35486292 p=10 *)
Lemma bsim_5644_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1RE0RB_1LF1RA_1LG0LF_1RC1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35486308). vm_cast_no_check (eq_refl (Some true)). Qed.
