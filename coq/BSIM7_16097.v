(* BSIM7_16097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19256762812 ops=20179639 p=4 *)
Lemma bsim_16097_00 : halts (TM_from_str "1RB1LD_1LC1RG_0RA1LC_1RA0LE_1RC0LF_0RD0LE_---0RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 20179655). vm_cast_no_check (eq_refl (Some true)). Qed.
