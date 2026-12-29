(* BSIM7_7286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7105081992892620 ops=269989911 p=12 *)
Lemma bsim_7286_00 : halts (TM_from_str "1RB1RD_1RC0LG_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 269989927). vm_cast_no_check (eq_refl (Some true)). Qed.
