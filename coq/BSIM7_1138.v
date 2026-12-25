(* BSIM7_1138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48559733985881 ops=21715179 p=12 *)
Lemma bsim_1138_00 : halts (TM_from_str "1RB1RF_1LC0LD_1RB1LB_0LG1LE_1RA0LA_0RA1RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21715195). vm_cast_no_check (eq_refl (Some true)). Qed.
