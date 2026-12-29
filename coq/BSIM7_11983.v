(* BSIM7_11983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50941040593775 ops=26256656 p=12 *)
Lemma bsim_11983_00 : halts (TM_from_str "1RB1LC_0RC---_1RD0LE_1LE1RF_0LA0LE_0RG1RB_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26256672). vm_cast_no_check (eq_refl (Some true)). Qed.
