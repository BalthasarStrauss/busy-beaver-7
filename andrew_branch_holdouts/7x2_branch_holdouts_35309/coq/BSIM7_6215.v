(* BSIM7_6215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=683860693611173 ops=104558934 p=12 *)
Lemma bsim_6215_00 : halts (TM_from_str "1RB1LE_1LC1RE_1RF0LD_0LE0LD_0RB0LG_0RA1RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 104558950). vm_cast_no_check (eq_refl (Some true)). Qed.
