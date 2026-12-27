(* BSIM7_10322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15581251522468 ops=44029290 p=12 *)
Lemma bsim_10322_00 : halts (TM_from_str "1RB0RC_1LC1RF_1RF1LD_0LE0LC_0RA0LG_1RE0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44029306). vm_cast_no_check (eq_refl (Some true)). Qed.
