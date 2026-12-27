(* BSIM7_9433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71735297243930 ops=42404027 p=7 *)
Lemma bsim_9433_00 : halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1LG_1LB1LD_1RB1RA_0LC0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 42404043). vm_cast_no_check (eq_refl (Some true)). Qed.
