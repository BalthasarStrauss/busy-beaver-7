(* BSIM7_15214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51955299619016 ops=22086594 p=12 *)
Lemma bsim_15214_00 : halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA0RC_1RB1LF_1LB1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086610). vm_cast_no_check (eq_refl (Some true)). Qed.
