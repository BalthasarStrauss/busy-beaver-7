(* BSIM7_13332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30734548106115 ops=23546228 p=10 *)
Lemma bsim_13332_00 : halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0RE_0RA0LB_0RD---_0LC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23546244). vm_cast_no_check (eq_refl (Some true)). Qed.
