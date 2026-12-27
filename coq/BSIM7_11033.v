(* BSIM7_11033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37321836114966 ops=22779439 p=12 *)
Lemma bsim_11033_00 : halts (TM_from_str "1RB1LG_0RC1LE_0RD1RF_1LE---_0LA0LD_1LB0RF_0LC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22779455). vm_cast_no_check (eq_refl (Some true)). Qed.
