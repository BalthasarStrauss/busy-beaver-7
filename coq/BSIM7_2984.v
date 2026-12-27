(* BSIM7_2984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198089016552 ops=27461131 p=9 *)
Lemma bsim_2984_00 : halts (TM_from_str "1RB1LD_0RC1LC_0RD0LA_1RE0LF_1LB1LE_1RA1LG_---1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27461147). vm_cast_no_check (eq_refl (Some true)). Qed.
