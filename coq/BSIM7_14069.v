(* BSIM7_14069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45506102924 ops=22960985 p=12 *)
Lemma bsim_14069_00 : halts (TM_from_str "1RB0RC_0RC0RG_1RD1RE_0LC1RA_1LE0LF_1LC1LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22961001). vm_cast_no_check (eq_refl (Some true)). Qed.
