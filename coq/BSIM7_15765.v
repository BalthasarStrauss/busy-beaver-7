(* BSIM7_15765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7026359769853 ops=20728825 p=10 *)
Lemma bsim_15765_00 : halts (TM_from_str "1RB1LA_1LC1RC_0RE0LD_1LC1LB_1RG1RF_0RA0RF_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20728841). vm_cast_no_check (eq_refl (Some true)). Qed.
