(* BSIM7_6397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75325554452032 ops=23153915 p=7 *)
Lemma bsim_6397_00 : halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE1LD_0LF0LD_1LB1LG_0RA1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23153931). vm_cast_no_check (eq_refl (Some true)). Qed.
