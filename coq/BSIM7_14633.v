(* BSIM7_14633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13496507166254 ops=25549245 p=8 *)
Lemma bsim_14633_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD0LB_1LA1RG_---1LF_1LA0LF_1RC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25549261). vm_cast_no_check (eq_refl (Some true)). Qed.
