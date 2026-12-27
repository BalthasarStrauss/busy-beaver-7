(* BSIM7_11407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223297779941475 ops=47250206 p=6 *)
Lemma bsim_11407_00 : halts (TM_from_str "1RB0LD_1LC0RC_1RD0LC_0LE1RF_1LC0RD_0RG---_1RA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47250222). vm_cast_no_check (eq_refl (Some true)). Qed.
