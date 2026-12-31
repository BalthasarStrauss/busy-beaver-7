(* BSIM7_17531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018248331966 ops=20717335 p=12 *)
Lemma bsim_17531_00 : halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LC1LD_---0RF_1LC0RG_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717351). vm_cast_no_check (eq_refl (Some true)). Qed.
