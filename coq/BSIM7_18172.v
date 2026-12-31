(* BSIM7_18172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48559733985881 ops=21715179 p=12 *)
Lemma bsim_18172_00 : halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1RE0LE_1RB1RF_0RE1RF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21715195). vm_cast_no_check (eq_refl (Some true)). Qed.
