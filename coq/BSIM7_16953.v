(* BSIM7_16953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27213074228577 ops=23426943 p=10 *)
Lemma bsim_16953_00 : halts (TM_from_str "1RB1LE_1RC0LF_0RD0RC_1LE1RF_1LA0LE_0RG1RA_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23426959). vm_cast_no_check (eq_refl (Some true)). Qed.
