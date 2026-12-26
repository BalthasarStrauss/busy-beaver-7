(* BSIM7_1680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301679417916 ops=25172760 p=12 *)
Lemma bsim_1680_00 : halts (TM_from_str "1RB0LC_0LA---_1LD0RB_1RE0LC_0RF0LF_1RC0RG_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
