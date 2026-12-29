(* BSIM7_13817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754178001618 ops=22255276 p=10 *)
Lemma bsim_13817_00 : halts (TM_from_str "1RB---_0LC0RF_1LD1LC_1RE0LB_0RA1RE_1LC0RG_1LF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22255292). vm_cast_no_check (eq_refl (Some true)). Qed.
