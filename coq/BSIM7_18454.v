(* BSIM7_18454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51692769135970 ops=23322197 p=12 *)
Lemma bsim_18454_00 : halts (TM_from_str "1RB---_1LC0RB_0LE0LD_0LC1RB_1RF1RD_1RG0LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322213). vm_cast_no_check (eq_refl (Some true)). Qed.
