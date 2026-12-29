(* BSIM7_11754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96070078830 ops=28553575 p=12 *)
Lemma bsim_11754_00 : halts (TM_from_str "1RB1RD_1LC0LE_0LD1LB_0RA1LB_1RC1LF_1RG0LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28553591). vm_cast_no_check (eq_refl (Some true)). Qed.
