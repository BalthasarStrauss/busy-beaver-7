(* BSIM7_15823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50722228121 ops=27480531 p=6 *)
Lemma bsim_15823_00 : halts (TM_from_str "1RB0LF_0LC1LE_0RA1LD_1LB0RD_1LC1RD_1LG---_0LA1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27480547). vm_cast_no_check (eq_refl (Some true)). Qed.
