(* BSIM7_15260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61533140165 ops=26317103 p=12 *)
Lemma bsim_15260_00 : halts (TM_from_str "1RB0RC_1RC1RA_1LC1LD_0LE1LD_1RF1LA_0RG1LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317119). vm_cast_no_check (eq_refl (Some true)). Qed.
