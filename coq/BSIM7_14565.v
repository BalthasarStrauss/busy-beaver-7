(* BSIM7_14565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16689352338035 ops=20018657 p=12 *)
Lemma bsim_14565_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RG_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20018673). vm_cast_no_check (eq_refl (Some true)). Qed.
