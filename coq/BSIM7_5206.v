(* BSIM7_5206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=601158383571227 ops=21832750 p=12 *)
Lemma bsim_5206_00 : halts (TM_from_str "1RB1RG_1RC1RB_1LD1LE_1LE0RD_1LF0LC_1LG---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21832766). vm_cast_no_check (eq_refl (Some true)). Qed.
