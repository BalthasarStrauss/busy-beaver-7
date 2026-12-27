(* BSIM7_11173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3753567607752 ops=46531578 p=12 *)
Lemma bsim_11173_00 : halts (TM_from_str "1RB1LE_0RC0LA_1RD1RF_1LA1RB_0LA0LC_0RD1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46531594). vm_cast_no_check (eq_refl (Some true)). Qed.
