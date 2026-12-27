(* BSIM7_3236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38604553361489 ops=27655480 p=12 *)
Lemma bsim_3236_00 : halts (TM_from_str "1RB1LE_0RC---_1RD0LC_1RE0LG_1LF0RG_1LC0LA_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27655496). vm_cast_no_check (eq_refl (Some true)). Qed.
