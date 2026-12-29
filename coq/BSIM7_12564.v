(* BSIM7_12564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99848841007279 ops=38911348 p=5 *)
Lemma bsim_12564_00 : halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RD---_0RE1RC") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 38911364). vm_cast_no_check (eq_refl (Some true)). Qed.
