(* BSIM7_8570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158329724733701 ops=26763679 p=12 *)
Lemma bsim_8570_00 : halts (TM_from_str "1RB0LE_0RC1RB_1LD0RG_1LE0LE_1RF0LD_0RA0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26763695). vm_cast_no_check (eq_refl (Some true)). Qed.
