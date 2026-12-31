(* BSIM7_18749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119573692963710 ops=24743678 p=12 *)
Lemma bsim_18749_00 : halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0RB1RE_1RA1LF_1RG0LF_0LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24743694). vm_cast_no_check (eq_refl (Some true)). Qed.
