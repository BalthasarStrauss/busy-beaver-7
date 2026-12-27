(* BSIM7_6431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28941407847273 ops=26377704 p=11 *)
Lemma bsim_6431_00 : halts (TM_from_str "1RB1LB_0RC1RE_1LD---_0LE1LG_1RE0RF_1LC1RA_0LD0LG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 26377720). vm_cast_no_check (eq_refl (Some true)). Qed.
