(* BSIM7_5857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50628752178816 ops=36414494 p=12 *)
Lemma bsim_5857_00 : halts (TM_from_str "1RB0RG_0RC1RA_0RD0LD_1LE---_1LF1LE_1LG0LE_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36414510). vm_cast_no_check (eq_refl (Some true)). Qed.
