(* BSIM7_13906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13140368343828 ops=22961456 p=9 *)
Lemma bsim_13906_00 : halts (TM_from_str "1RB1LA_0RC1LF_1RD1RC_1RE0RG_1LA---_1LD0LA_0RB1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22961472). vm_cast_no_check (eq_refl (Some true)). Qed.
