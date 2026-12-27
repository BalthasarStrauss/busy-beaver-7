(* BSIM7_4214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124030400169 ops=27689186 p=12 *)
Lemma bsim_4214_00 : halts (TM_from_str "1RB1RF_1LC1RB_1RG0LD_1RE0RG_1RA1LB_0RD---_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27689202). vm_cast_no_check (eq_refl (Some true)). Qed.
