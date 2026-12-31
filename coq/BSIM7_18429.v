(* BSIM7_18429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19915146992218 ops=22147548 p=12 *)
Lemma bsim_18429_00 : halts (TM_from_str "1RB0RD_1LC---_1LE1LD_1RE0LA_1RG0LF_1LE1LC_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22147564). vm_cast_no_check (eq_refl (Some true)). Qed.
