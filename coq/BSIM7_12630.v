(* BSIM7_12630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45935114611493 ops=21654247 p=9 *)
Lemma bsim_12630_00 : halts (TM_from_str "1RB1LE_1RC0LB_1RD0LB_1LA0RG_1RF0LC_1RD0RA_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21654263). vm_cast_no_check (eq_refl (Some true)). Qed.
