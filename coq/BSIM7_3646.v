(* BSIM7_3646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190742803541260 ops=40037891 p=12 *)
Lemma bsim_3646_00 : halts (TM_from_str "1RB---_1RC1RG_1LD1RE_0RF1LC_0RA0LD_1LA0LE_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40037907). vm_cast_no_check (eq_refl (Some true)). Qed.
