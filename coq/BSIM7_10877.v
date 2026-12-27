(* BSIM7_10877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138919983638112 ops=45817800 p=12 *)
Lemma bsim_10877_00 : halts (TM_from_str "1RB0RB_1LC0RF_1RE1LD_1LC0LD_1LB1RE_---1RG_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45817816). vm_cast_no_check (eq_refl (Some true)). Qed.
