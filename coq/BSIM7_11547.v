(* BSIM7_11547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177115102290507 ops=29031399 p=12 *)
Lemma bsim_11547_00 : halts (TM_from_str "1RB0RG_1LC1LF_0LE1LD_0LB1RB_1RA0LC_---1LE_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29031415). vm_cast_no_check (eq_refl (Some true)). Qed.
