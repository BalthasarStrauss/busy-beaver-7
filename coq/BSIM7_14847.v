(* BSIM7_14847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979383 ops=21075990 p=12 *)
Lemma bsim_14847_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RF_1LG0LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
