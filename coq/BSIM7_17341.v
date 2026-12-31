(* BSIM7_17341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34969949168318 ops=23240255 p=12 *)
Lemma bsim_17341_00 : halts (TM_from_str "1RB---_1LC0LF_1RF1LD_0LE0LA_1LB0RF_0RD0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23240271). vm_cast_no_check (eq_refl (Some true)). Qed.
