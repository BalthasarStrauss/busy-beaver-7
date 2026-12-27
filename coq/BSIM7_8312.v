(* BSIM7_8312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121193797246 ops=39076444 p=12 *)
Lemma bsim_8312_00 : halts (TM_from_str "1RB1LF_1RC1RB_1RD1RB_1LE1RF_0LG1RD_1LA0RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39076460). vm_cast_no_check (eq_refl (Some true)). Qed.
