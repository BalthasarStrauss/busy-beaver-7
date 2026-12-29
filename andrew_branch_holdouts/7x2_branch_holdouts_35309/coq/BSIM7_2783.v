(* BSIM7_2783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1309644221649 ops=23798796 p=8 *)
Lemma bsim_2783_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LA1LG_1RB0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23798812). vm_cast_no_check (eq_refl (Some true)). Qed.
