(* BSIM7_7287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6090070275467476 ops=269989911 p=12 *)
Lemma bsim_7287_00 : halts (TM_from_str "1RB1RD_1RC0LG_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 269989927). vm_cast_no_check (eq_refl (Some true)). Qed.
