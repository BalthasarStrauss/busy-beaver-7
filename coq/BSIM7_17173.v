(* BSIM7_17173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53641964228352 ops=23922936 p=8 *)
Lemma bsim_17173_00 : halts (TM_from_str "1RB1LC_1RC0LB_0RD0RF_1LE1RA_1LB0LE_1RG1RE_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23922952). vm_cast_no_check (eq_refl (Some true)). Qed.
