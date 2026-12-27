(* BSIM7_8937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76824493789850 ops=41113329 p=6 *)
Lemma bsim_8937_00 : halts (TM_from_str "1RB0LF_1RC0LF_0RD0RC_1LE0LA_1LD1LG_1RE0LB_---1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41113345). vm_cast_no_check (eq_refl (Some true)). Qed.
