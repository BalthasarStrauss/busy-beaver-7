(* BSIM7_5247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656112611804 ops=27139717 p=12 *)
Lemma bsim_5247_00 : halts (TM_from_str "1RB1LD_1LC0RC_0LF0LD_1RE0LB_1RB0RE_0RD1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
