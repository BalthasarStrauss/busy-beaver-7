(* BSIM7_1260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34320384767765 ops=22624284 p=12 *)
Lemma bsim_1260_00 : halts (TM_from_str "1RB0RC_0RC1RE_0RD1RD_1LE1RA_1LF1RG_0LB0LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22624300). vm_cast_no_check (eq_refl (Some true)). Qed.
