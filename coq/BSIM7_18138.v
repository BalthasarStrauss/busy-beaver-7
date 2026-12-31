(* BSIM7_18138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010261589625 ops=20926115 p=12 *)
Lemma bsim_18138_00 : halts (TM_from_str "1RB---_1LC1RG_1RB0RD_1RG1RE_1LF1RC_0LD0LF_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926131). vm_cast_no_check (eq_refl (Some true)). Qed.
