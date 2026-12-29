(* BSIM7_12751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=366691013231917 ops=37770194 p=12 *)
Lemma bsim_12751_00 : halts (TM_from_str "1RB1RC_1LC0RA_0RE1LD_1RB1RG_0RB1RF_1RB---_0LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37770210). vm_cast_no_check (eq_refl (Some true)). Qed.
