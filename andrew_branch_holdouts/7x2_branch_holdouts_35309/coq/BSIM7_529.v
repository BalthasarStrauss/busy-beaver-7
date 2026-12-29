(* BSIM7_529.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49392272676 ops=1055982 p=12 *)
Lemma bsim_529_00 : halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_1LF1RG_0LA0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1055998). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49392272676 ops=1055983 p=12 *)
Lemma bsim_529_01 : halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_1LF0LG_0LA0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1055999). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49392272676 ops=1055983 p=12 *)
Lemma bsim_529_02 : halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_1LF1LG_0LA0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1055999). vm_cast_no_check (eq_refl (Some true)). Qed.
