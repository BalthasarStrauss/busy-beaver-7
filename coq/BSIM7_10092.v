(* BSIM7_10092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607601394976 ops=24560295 p=12 *)
Lemma bsim_10092_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RA_0LE0RB_1RF1LG_1RD---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24560311). vm_cast_no_check (eq_refl (Some true)). Qed.
