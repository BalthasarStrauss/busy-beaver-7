(* BSIM7_13165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28146627709432 ops=26795675 p=12 *)
Lemma bsim_13165_00 : halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_0LE---_1LA1LE_0RA1RG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26795691). vm_cast_no_check (eq_refl (Some true)). Qed.
