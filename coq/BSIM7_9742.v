(* BSIM7_9742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82787327635 ops=42767634 p=12 *)
Lemma bsim_9742_00 : halts (TM_from_str "1RB0LE_1LC1RC_1RF1RD_0RC1LA_1LA1RD_1LG0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42767650). vm_cast_no_check (eq_refl (Some true)). Qed.
