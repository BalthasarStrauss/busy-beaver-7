(* BSIM7_18344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6057071186549 ops=20324833 p=10 *)
Lemma bsim_18344_00 : halts (TM_from_str "1RB0RE_0LC0RD_0LD1LC_1RA1LD_1LB1RF_0RG0RA_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20324849). vm_cast_no_check (eq_refl (Some true)). Qed.
