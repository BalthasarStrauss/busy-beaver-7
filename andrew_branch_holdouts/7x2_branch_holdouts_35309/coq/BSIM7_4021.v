(* BSIM7_4021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=4120611370 ops=39602216 p=12 *)
Lemma bsim_4021_00 : ~ halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1RA0RG_1RE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 39602232). vm_cast_no_check (eq_refl (Some false)). Qed.
