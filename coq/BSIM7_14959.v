(* BSIM7_14959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48794962993 ops=23227665 p=12 *)
Lemma bsim_14959_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RC_1RF1LG_0RB0LD_0LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227681). vm_cast_no_check (eq_refl (Some true)). Qed.
