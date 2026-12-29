(* BSIM7_14552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40633829473673 ops=25337391 p=6 *)
Lemma bsim_14552_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LE1LC_1LF0LE_1LB1LG_0RG0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25337407). vm_cast_no_check (eq_refl (Some true)). Qed.
