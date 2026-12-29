(* BSIM7_1013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53161162824 ops=2057818 p=8 *)
Lemma bsim_1013_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD0RG_0LE1LF_1LB1LE_1RE1RB_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2057834). vm_cast_no_check (eq_refl (Some true)). Qed.
