(* BSIM7_7485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129615861191 ops=355721721 p=12 *)
Lemma bsim_7485_00 : halts (TM_from_str "1RB0RB_1RC1RG_1RD0RA_1LE0RC_0LF0LD_0LB0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 355721737). vm_cast_no_check (eq_refl (Some true)). Qed.
