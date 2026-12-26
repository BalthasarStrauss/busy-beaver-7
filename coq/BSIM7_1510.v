(* BSIM7_1510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150734079278686 ops=24450166 p=10 *)
Lemma bsim_1510_00 : halts (TM_from_str "1RB---_1LC0RB_1RF1LD_1LE0LC_0LB1LG_1RF1RB_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24450182). vm_cast_no_check (eq_refl (Some true)). Qed.
