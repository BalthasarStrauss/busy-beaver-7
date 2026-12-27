(* BSIM7_8886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18428163806232 ops=40944589 p=12 *)
Lemma bsim_8886_00 : halts (TM_from_str "1RB1RF_0RC0LB_1LD---_1LE1LF_1LF0LB_1RG1LG_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40944605). vm_cast_no_check (eq_refl (Some true)). Qed.
