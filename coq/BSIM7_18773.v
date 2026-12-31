(* BSIM7_18773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633009 ops=24826835 p=12 *)
Lemma bsim_18773_00 : halts (TM_from_str "1RB1RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---_1LG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
