(* BSIM7_5499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50343807684312 ops=35212678 p=12 *)
Lemma bsim_5499_00 : halts (TM_from_str "1RB1RF_1RC1RE_1LD0LC_0RE1LC_0RA1LA_---1RG_1RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35212694). vm_cast_no_check (eq_refl (Some true)). Qed.
