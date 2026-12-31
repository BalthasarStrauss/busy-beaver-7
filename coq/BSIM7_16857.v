(* BSIM7_16857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35130631852566 ops=23205620 p=12 *)
Lemma bsim_16857_00 : halts (TM_from_str "1RB---_1LC1RE_0RB0LD_1LB0LG_1RB1RF_1RC1RA_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23205636). vm_cast_no_check (eq_refl (Some true)). Qed.
