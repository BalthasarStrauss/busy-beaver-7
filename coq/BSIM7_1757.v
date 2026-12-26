(* BSIM7_1757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=473013382374 ops=25898305 p=8 *)
Lemma bsim_1757_00 : halts (TM_from_str "1RB0RF_0RC0RG_0LD---_1LE1LD_1RA0LD_1RG0RE_1RD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25898321). vm_cast_no_check (eq_refl (Some true)). Qed.
