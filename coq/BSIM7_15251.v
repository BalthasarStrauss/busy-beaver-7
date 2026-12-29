(* BSIM7_15251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108377196181 ops=26175806 p=12 *)
Lemma bsim_15251_00 : halts (TM_from_str "1RB---_0RC1LG_1LD0RD_1LE0LF_1RD0LB_0LG0RA_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26175822). vm_cast_no_check (eq_refl (Some true)). Qed.
