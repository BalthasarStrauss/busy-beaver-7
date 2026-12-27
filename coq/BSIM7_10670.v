(* BSIM7_10670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=441021655339753 ops=38121210 p=12 *)
Lemma bsim_10670_00 : halts (TM_from_str "1RB0RD_1LC1RC_1LE0RA_1LA0RE_1RF1LE_---0LG_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38121226). vm_cast_no_check (eq_refl (Some true)). Qed.
