(* BSIM7_2730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21841016711 ops=27246087 p=12 *)
Lemma bsim_2730_00 : halts (TM_from_str "1RB0RC_1RC1LC_1LD0LD_1RF1LE_1LF1LA_0RA1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27246103). vm_cast_no_check (eq_refl (Some true)). Qed.
