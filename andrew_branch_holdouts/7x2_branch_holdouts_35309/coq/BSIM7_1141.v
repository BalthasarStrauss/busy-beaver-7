(* BSIM7_1141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367655268192 ops=2330380 p=12 *)
Lemma bsim_1141_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF0LG_1RA1LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
