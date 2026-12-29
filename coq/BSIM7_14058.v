(* BSIM7_14058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51955299619016 ops=22086594 p=12 *)
Lemma bsim_14058_00 : halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RC_1RB1LE_1LB1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086610). vm_cast_no_check (eq_refl (Some true)). Qed.
