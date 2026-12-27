(* BSIM7_6253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184223896784 ops=38094587 p=12 *)
Lemma bsim_6253_00 : halts (TM_from_str "1RB0LC_1RC1RC_1LD1RC_---1LE_1LA0LF_1LG1RG_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094603). vm_cast_no_check (eq_refl (Some true)). Qed.
