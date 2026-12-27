(* BSIM7_5401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72039405470 ops=27355627 p=12 *)
Lemma bsim_5401_00 : halts (TM_from_str "1RB1LD_0RC1RE_1LC0LA_0LE1LD_1RF0LF_1RG0RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27355643). vm_cast_no_check (eq_refl (Some true)). Qed.
