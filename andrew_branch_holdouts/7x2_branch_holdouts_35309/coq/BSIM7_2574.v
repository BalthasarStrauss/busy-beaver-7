(* BSIM7_2574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12999081891034 ops=17772174 p=12 *)
Lemma bsim_2574_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_1LF1RD_1RG0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17772190). vm_cast_no_check (eq_refl (Some true)). Qed.
