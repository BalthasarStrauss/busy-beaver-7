(* BSIM7_6208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123182553412847 ops=101726683 p=12 *)
Lemma bsim_6208_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0LG---_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 101726699). vm_cast_no_check (eq_refl (Some true)). Qed.
