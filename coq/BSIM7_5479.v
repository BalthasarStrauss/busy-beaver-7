(* BSIM7_5479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51060970781368 ops=34789061 p=12 *)
Lemma bsim_5479_00 : halts (TM_from_str "1RB0RB_0LC0RA_0RE1LD_1LC---_1RB1LF_0LG0LB_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.
