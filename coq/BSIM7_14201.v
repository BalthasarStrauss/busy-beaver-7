(* BSIM7_14201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74693866405531 ops=24469675 p=12 *)
Lemma bsim_14201_00 : halts (TM_from_str "1RB1RD_1LC0RB_1RG0LD_0LE---_0LF0RA_0RC1LF_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24469691). vm_cast_no_check (eq_refl (Some true)). Qed.
