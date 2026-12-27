(* BSIM7_10316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87615005521 ops=44008981 p=12 *)
Lemma bsim_10316_00 : halts (TM_from_str "1RB1RG_1LC0RD_0LE1LA_1LC1LA_1RF1LE_1RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44008997). vm_cast_no_check (eq_refl (Some true)). Qed.
