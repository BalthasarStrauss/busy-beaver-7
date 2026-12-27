(* BSIM7_10608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147342999206 ops=29137737 p=12 *)
Lemma bsim_10608_00 : halts (TM_from_str "1RB0RD_1LC1RF_1RD1LB_---1RE_1LF1LE_1RG0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29137753). vm_cast_no_check (eq_refl (Some true)). Qed.
