(* BSIM7_3786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414564547 ops=32458013 p=12 *)
Lemma bsim_3786_00 : halts (TM_from_str "1RB---_1RC1LB_1LD1RF_1LE1RD_0LD0LB_1RG0RD_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458029). vm_cast_no_check (eq_refl (Some true)). Qed.
