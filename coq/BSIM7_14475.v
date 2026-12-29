(* BSIM7_14475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633014 ops=25172760 p=12 *)
Lemma bsim_14475_00 : halts (TM_from_str "1RB1LD_1LC0RA_0LF1RD_0RB0LE_---1LB_1LA0LG_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
