(* BSIM7_14374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3336246367927 ops=24931792 p=8 *)
Lemma bsim_14374_00 : halts (TM_from_str "1RB1LG_1RC0RA_1LD0RB_1LE0LE_1LB1LF_0LG---_0LC0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24931808). vm_cast_no_check (eq_refl (Some true)). Qed.
