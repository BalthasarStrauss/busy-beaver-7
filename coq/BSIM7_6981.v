(* BSIM7_6981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53559135942 ops=27130440 p=12 *)
Lemma bsim_6981_00 : halts (TM_from_str "1RB1RD_1LC0LA_0RD1LB_0RG1RE_1LF1RD_---0LE_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27130456). vm_cast_no_check (eq_refl (Some true)). Qed.
