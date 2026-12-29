(* BSIM7_6630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16019709064 ops=151091605 p=12 *)
Lemma bsim_6630_00 : halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0LE1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 151091621). vm_cast_no_check (eq_refl (Some true)). Qed.
