(* BSIM7_13871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10115310224248 ops=20438571 p=12 *)
Lemma bsim_13871_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB1RF_1LA0LE_0RG0RD_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20438587). vm_cast_no_check (eq_refl (Some true)). Qed.
