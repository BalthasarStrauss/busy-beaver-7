(* BSIM7_16136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23691610385492 ops=20367135 p=12 *)
Lemma bsim_16136_00 : halts (TM_from_str "1RB0RC_1LC1RG_0RE1LD_0LB1LE_0LF1RF_1RD0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367151). vm_cast_no_check (eq_refl (Some true)). Qed.
