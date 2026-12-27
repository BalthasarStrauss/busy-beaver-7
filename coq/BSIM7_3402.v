(* BSIM7_3402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134841489635 ops=38966554 p=12 *)
Lemma bsim_3402_00 : halts (TM_from_str "1RB1RE_1LC0LE_1RD1LB_---1RA_1RG1RF_0RE1LB_0LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38966570). vm_cast_no_check (eq_refl (Some true)). Qed.
