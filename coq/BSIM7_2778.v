(* BSIM7_2778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51061016442888 ops=34789061 p=12 *)
Lemma bsim_2778_00 : halts (TM_from_str "1RB1LE_0LC0RG_0RA1LD_1LC---_0LF0LB_1LA0RD_0LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.
