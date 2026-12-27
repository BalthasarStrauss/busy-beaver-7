(* BSIM7_7229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57307627246418 ops=21632179 p=12 *)
Lemma bsim_7229_00 : halts (TM_from_str "1RB0RD_1LC---_1LD0LD_1RE0LC_0RF1RG_1LC1RE_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21632195). vm_cast_no_check (eq_refl (Some true)). Qed.
