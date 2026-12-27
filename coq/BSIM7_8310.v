(* BSIM7_8310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2833083960760 ops=39066958 p=12 *)
Lemma bsim_8310_00 : halts (TM_from_str "1RB0LD_0RC1RF_1LC0RA_1LE1RG_0RB1LA_1RA0RD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39066974). vm_cast_no_check (eq_refl (Some true)). Qed.
