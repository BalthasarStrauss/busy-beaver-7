(* BSIM7_7695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92336487237 ops=469598061 p=8 *)
Lemma bsim_7695_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LA1LA_1LE0RD_0LF---_0RA0LG_1RA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 469598077). vm_cast_no_check (eq_refl (Some true)). Qed.
