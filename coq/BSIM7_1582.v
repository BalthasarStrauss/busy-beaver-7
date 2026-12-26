(* BSIM7_1582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67085653924 ops=24810143 p=12 *)
Lemma bsim_1582_00 : halts (TM_from_str "1RB1LG_1RC1RA_1RD0LB_1LD1RE_0RF1LE_---1RC_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24810159). vm_cast_no_check (eq_refl (Some true)). Qed.
