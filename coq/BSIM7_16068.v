(* BSIM7_16068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137260946054338 ops=22443100 p=12 *)
Lemma bsim_16068_00 : halts (TM_from_str "1RB0RC_0LC0RD_1RG1LA_1LE---_0LF1LC_0RC0LE_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22443116). vm_cast_no_check (eq_refl (Some true)). Qed.
