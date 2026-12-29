(* BSIM7_15289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18953273603796 ops=20367129 p=12 *)
Lemma bsim_15289_00 : halts (TM_from_str "1RB0RC_1LC0RG_0RE1LD_1RA1LE_0LF1RF_1RD0LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367145). vm_cast_no_check (eq_refl (Some true)). Qed.
