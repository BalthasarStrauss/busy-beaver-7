(* BSIM7_12505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45041913779060 ops=29554157 p=12 *)
Lemma bsim_12505_00 : halts (TM_from_str "1RB0RC_1RC0LE_1LD1RF_1LD1LB_1RD1LE_---1RG_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29554173). vm_cast_no_check (eq_refl (Some true)). Qed.
