(* BSIM7_012.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15897542367 ops=479009 p=10 *)
Lemma bsim_012_00 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB1LG_0RE0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15897542366 ops=479009 p=10 *)
Lemma bsim_012_01 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB1LG_0RE0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15897542366 ops=479009 p=10 *)
Lemma bsim_012_02 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB1LG_0RE1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.
