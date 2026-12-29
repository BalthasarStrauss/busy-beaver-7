(* BSIM7_11504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49702058800 ops=22379501 p=12 *)
Lemma bsim_11504_00 : halts (TM_from_str "1RB1LD_1RC1RE_0LA1RB_0LE0LB_0RB1LF_1LG0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
