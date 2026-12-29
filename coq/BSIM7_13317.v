(* BSIM7_13317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35862857493591 ops=22375568 p=12 *)
Lemma bsim_13317_00 : halts (TM_from_str "1RB1LF_0RC1RF_1RD1RG_1LE0LD_1RF0LD_1RA0RE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22375584). vm_cast_no_check (eq_refl (Some true)). Qed.
