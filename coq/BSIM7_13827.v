(* BSIM7_13827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66248236028 ops=22379501 p=12 *)
Lemma bsim_13827_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LD0RB_0LE0LA_0RA1LF_0LG0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
