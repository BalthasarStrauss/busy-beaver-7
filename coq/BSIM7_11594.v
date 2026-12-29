(* BSIM7_11594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50734069467304 ops=35110996 p=12 *)
Lemma bsim_11594_00 : halts (TM_from_str "1RB0LC_1LC---_1LD1LB_1LE0RE_1RF0LC_0RF1RG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35111012). vm_cast_no_check (eq_refl (Some true)). Qed.
