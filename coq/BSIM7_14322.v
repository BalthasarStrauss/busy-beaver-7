(* BSIM7_14322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186802016 ops=21075990 p=12 *)
Lemma bsim_14322_00 : halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RB1LD_---1RF_1RA1LC_1RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
