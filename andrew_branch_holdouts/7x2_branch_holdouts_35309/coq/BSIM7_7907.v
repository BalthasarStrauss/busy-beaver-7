(* BSIM7_7907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=568232493307 ops=853857641 p=12 *)
Lemma bsim_7907_00 : halts (TM_from_str "1RB0LG_1LC1RF_0RF1LD_0LE1LB_1RA0LG_0RA1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 853857657). vm_cast_no_check (eq_refl (Some true)). Qed.
