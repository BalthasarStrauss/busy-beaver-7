(* BSIM7_6072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62837294995717 ops=37522457 p=12 *)
Lemma bsim_6072_00 : halts (TM_from_str "1RB0LE_0RC1RG_1LD0RB_0LE1LD_1RF0LD_1RB---_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37522473). vm_cast_no_check (eq_refl (Some true)). Qed.
