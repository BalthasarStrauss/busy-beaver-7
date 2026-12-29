(* BSIM7_6467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906977619611724 ops=131396042 p=8 *)
Lemma bsim_6467_00 : halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LC1LE_0RA1LF_0LG1RC_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 131396058). vm_cast_no_check (eq_refl (Some true)). Qed.
