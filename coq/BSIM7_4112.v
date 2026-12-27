(* BSIM7_4112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35718137202 ops=32954873 p=12 *)
Lemma bsim_4112_00 : halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_1RE---_1LB0LE_1RA1LE_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32954889). vm_cast_no_check (eq_refl (Some true)). Qed.
