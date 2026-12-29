(* BSIM7_14250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74873005102620 ops=22895498 p=12 *)
Lemma bsim_14250_00 : halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LE0LB_0LG0LF_0LD---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22895514). vm_cast_no_check (eq_refl (Some true)). Qed.
