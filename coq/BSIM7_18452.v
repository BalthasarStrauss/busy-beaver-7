(* BSIM7_18452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7647899154996 ops=23313310 p=12 *)
Lemma bsim_18452_00 : halts (TM_from_str "1RB1LC_1LA0LE_1LD0RA_1LB0LG_0LC1RF_0RE0RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23313326). vm_cast_no_check (eq_refl (Some true)). Qed.
