(* BSIM7_11317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186714198224570 ops=46821721 p=8 *)
Lemma bsim_11317_00 : halts (TM_from_str "1RB1RG_1RC0RG_1LD1LB_0LB0LE_0LF0RD_1RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
