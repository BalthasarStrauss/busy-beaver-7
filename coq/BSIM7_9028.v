(* BSIM7_9028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88091196264007 ops=41398550 p=12 *)
Lemma bsim_9028_00 : halts (TM_from_str "1RB0LF_1RC0RD_0RD0RG_1RE1RG_1LA0LA_1LE0LA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41398566). vm_cast_no_check (eq_refl (Some true)). Qed.
