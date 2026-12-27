(* BSIM7_5017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72027384260 ops=27355627 p=12 *)
Lemma bsim_5017_00 : halts (TM_from_str "1RB1LD_0RC1RE_1LC0LA_0LE1LD_1RF0LF_1RG0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27355643). vm_cast_no_check (eq_refl (Some true)). Qed.
