(* BSIM7_11830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46362231732821 ops=28229155 p=12 *)
Lemma bsim_11830_00 : halts (TM_from_str "1RB1RF_0RC1RE_1LD0RG_0LE0LD_1RA1LD_0RC---_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.
