(* BSIM7_12094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137363726920 ops=22322915 p=8 *)
Lemma bsim_12094_00 : halts (TM_from_str "1RB1RE_0RC1LC_1LD0RC_0LE---_1RG0LF_0LC1RD_0RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22322931). vm_cast_no_check (eq_refl (Some true)). Qed.
