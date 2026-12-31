(* BSIM7_17174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000726160589 ops=23926433 p=12 *)
Lemma bsim_17174_00 : halts (TM_from_str "1RB0LB_1RC0LB_1LD0RE_1LB0LA_0RF0RG_0LA0LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926449). vm_cast_no_check (eq_refl (Some true)). Qed.
