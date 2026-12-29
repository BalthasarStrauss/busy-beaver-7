(* BSIM7_13992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48794962993 ops=23227665 p=12 *)
Lemma bsim_13992_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RE1LF_0RB0LG_0LD1RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227681). vm_cast_no_check (eq_refl (Some true)). Qed.
