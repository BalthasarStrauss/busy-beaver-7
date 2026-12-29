(* BSIM7_5531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109883 ops=88783828 p=9 *)
Lemma bsim_5531_00 : halts (TM_from_str "1RB0LD_0RC0RG_1RD---_0RE1LD_1LC1LF_1LA1RF_1RE0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783844). vm_cast_no_check (eq_refl (Some true)). Qed.
