(* BSIM7_7348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14892022642 ops=281444170 p=12 *)
Lemma bsim_7348_00 : halts (TM_from_str "1RB0RG_0LC0RB_0RA1LD_0LE1LF_1LB0LA_1LA0LB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 281444186). vm_cast_no_check (eq_refl (Some true)). Qed.
