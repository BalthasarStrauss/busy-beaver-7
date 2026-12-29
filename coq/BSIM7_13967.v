(* BSIM7_13967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11919443251232 ops=21634752 p=12 *)
Lemma bsim_13967_00 : halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1LC1LF_---1LA_1LG0LD_0LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21634768). vm_cast_no_check (eq_refl (Some true)). Qed.
