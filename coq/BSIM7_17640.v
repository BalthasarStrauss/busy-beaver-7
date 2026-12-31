(* BSIM7_17640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48446125431 ops=22164406 p=12 *)
Lemma bsim_17640_00 : halts (TM_from_str "1RB1RF_0RC1LA_1RD---_1LE0RG_0RC1LF_0LE0LD_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22164422). vm_cast_no_check (eq_refl (Some true)). Qed.
