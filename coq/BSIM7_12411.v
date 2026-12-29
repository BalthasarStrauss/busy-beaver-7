(* BSIM7_12411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2671164533260 ops=40264581 p=12 *)
Lemma bsim_12411_00 : halts (TM_from_str "1RB1LD_0RC---_1RD1LF_1LE1RF_0LA0LE_1RD0RG_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40264597). vm_cast_no_check (eq_refl (Some true)). Qed.
