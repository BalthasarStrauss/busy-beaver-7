(* BSIM7_7058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107534437109934 ops=36259966 p=12 *)
Lemma bsim_7058_00 : halts (TM_from_str "1RB1RD_1RC---_1RD0LE_1LC0RA_0LF1RD_1RG0LD_0RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36259982). vm_cast_no_check (eq_refl (Some true)). Qed.
