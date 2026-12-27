(* BSIM7_6212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=366691013231917 ops=37770194 p=12 *)
Lemma bsim_6212_00 : halts (TM_from_str "1RB---_1LC0RE_0RF1LD_1RB1RG_1RB1RC_0RB1RA_0LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37770210). vm_cast_no_check (eq_refl (Some true)). Qed.
