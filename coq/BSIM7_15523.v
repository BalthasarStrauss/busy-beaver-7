(* BSIM7_15523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103766598251 ops=26695312 p=12 *)
Lemma bsim_15523_00 : halts (TM_from_str "1RB1LF_0LC1RA_1LD1LB_0RE1LE_1LG0RA_1RC1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.
