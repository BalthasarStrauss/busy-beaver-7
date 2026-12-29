(* BSIM7_1009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=240643597771 ops=2035449 p=12 *)
Lemma bsim_1009_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2035465). vm_cast_no_check (eq_refl (Some true)). Qed.
