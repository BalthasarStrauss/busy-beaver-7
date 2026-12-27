(* BSIM7_9424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87697294863833 ops=42359053 p=8 *)
Lemma bsim_9424_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LC0RD_1RB0LE_1LF1LG_0LD0LF_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42359069). vm_cast_no_check (eq_refl (Some true)). Qed.
