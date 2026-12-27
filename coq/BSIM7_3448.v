(* BSIM7_3448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261714743286 ops=39289342 p=12 *)
Lemma bsim_3448_00 : halts (TM_from_str "1RB0LF_1RC0RF_0LD1RG_1LA0RE_1LD---_0LG0LC_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39289358). vm_cast_no_check (eq_refl (Some true)). Qed.
