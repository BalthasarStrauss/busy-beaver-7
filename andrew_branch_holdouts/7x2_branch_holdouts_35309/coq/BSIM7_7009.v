(* BSIM7_7009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1190735213212 ops=233821173 p=6 *)
Lemma bsim_7009_00 : halts (TM_from_str "1RB---_0RC0RA_1RD0RG_1LE1RC_0RF0LE_0LD1RB_1RC1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 233821189). vm_cast_no_check (eq_refl (Some true)). Qed.
