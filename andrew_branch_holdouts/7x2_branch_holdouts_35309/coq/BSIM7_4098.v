(* BSIM7_4098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302763867316 ops=43472288 p=12 *)
Lemma bsim_4098_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1LE_0RA1LB_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472304). vm_cast_no_check (eq_refl (Some true)). Qed.
