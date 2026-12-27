(* BSIM7_10464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=297227966721 ops=44618954 p=12 *)
Lemma bsim_10464_00 : halts (TM_from_str "1RB0RC_0RC0LB_1RD1RE_1LE1RG_0RD0LF_1LB---_1RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44618970). vm_cast_no_check (eq_refl (Some true)). Qed.
