(* BSIM7_1693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22253903157 ops=4091454 p=8 *)
Lemma bsim_1693_00 : halts (TM_from_str "1RB0RB_1RC0LD_1LB0RF_0RE0LB_1RF---_1RA1RG_0RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 4091470). vm_cast_no_check (eq_refl (Some true)). Qed.
