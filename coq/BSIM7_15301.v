(* BSIM7_15301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63694698286 ops=21261559 p=8 *)
Lemma bsim_15301_00 : halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LE1LA_0LC0LF_0RE0LG_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261575). vm_cast_no_check (eq_refl (Some true)). Qed.
