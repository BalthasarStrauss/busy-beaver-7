(* BSIM7_6554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10461208273408 ops=29370854 p=12 *)
Lemma bsim_6554_00 : halts (TM_from_str "1RB0RG_1RC0RG_1LD1RE_1RF0LC_0LD---_0RB0LA_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29370870). vm_cast_no_check (eq_refl (Some true)). Qed.
