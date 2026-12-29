(* BSIM7_12532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081237101772 ops=33164901 p=12 *)
Lemma bsim_12532_00 : halts (TM_from_str "1RB0LD_1LC0LG_1LD0LC_1RE0LC_0RA0RF_1RG---_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33164917). vm_cast_no_check (eq_refl (Some true)). Qed.
