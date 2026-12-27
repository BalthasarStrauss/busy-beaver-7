(* BSIM7_3014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146844853220463 ops=31533704 p=12 *)
Lemma bsim_3014_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LF1LD_1LE1LG_0LC0RC_1RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533720). vm_cast_no_check (eq_refl (Some true)). Qed.
