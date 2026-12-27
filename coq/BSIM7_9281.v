(* BSIM7_9281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10292687646234 ops=41641901 p=8 *)
Lemma bsim_9281_00 : halts (TM_from_str "1RB1LE_1RC0LF_1LD0RB_1RA0LE_1LD1LB_1LG0RD_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41641917). vm_cast_no_check (eq_refl (Some true)). Qed.
