(* BSIM7_3170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25541418610919 ops=20762701 p=12 *)
Lemma bsim_3170_00 : halts (TM_from_str "1RB1LE_1LC1RD_---1LD_1LA0RD_0LA1LF_0LE0LG_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20762717). vm_cast_no_check (eq_refl (Some true)). Qed.
