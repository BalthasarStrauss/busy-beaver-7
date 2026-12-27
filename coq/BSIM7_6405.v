(* BSIM7_6405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54933719731126 ops=23620514 p=12 *)
Lemma bsim_6405_00 : halts (TM_from_str "1RB---_0LC0LA_0RG1LD_1LE1LC_1RF0LB_1RD0RF_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620530). vm_cast_no_check (eq_refl (Some true)). Qed.
