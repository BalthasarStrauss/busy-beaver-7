(* BSIM7_11742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240722630 ops=26166763 p=12 *)
Lemma bsim_11742_00 : halts (TM_from_str "1RB0LG_1RC1LC_0RD0RF_0LE1RA_1LF---_1RD1LF_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166779). vm_cast_no_check (eq_refl (Some true)). Qed.
