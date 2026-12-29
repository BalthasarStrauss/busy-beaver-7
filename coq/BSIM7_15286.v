(* BSIM7_15286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11765143210352 ops=20247371 p=12 *)
Lemma bsim_15286_00 : halts (TM_from_str "1RB---_1RC0LD_0RD0RF_1LE1RC_1RC0LG_1RD0RA_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20247387). vm_cast_no_check (eq_refl (Some true)). Qed.
