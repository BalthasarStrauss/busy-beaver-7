(* BSIM7_4559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70132979020 ops=25633862 p=12 *)
Lemma bsim_4559_00 : halts (TM_from_str "1RB0RE_1RC1RF_0LD1LA_1RC1LD_1RG0LF_1RA1LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
