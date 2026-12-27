(* BSIM7_6074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19344674372970 ops=20020292 p=10 *)
Lemma bsim_6074_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LD1LB_0LE1LF_1RA1LF_0LG1LB_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20020308). vm_cast_no_check (eq_refl (Some true)). Qed.
