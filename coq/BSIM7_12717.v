(* BSIM7_12717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74529110466 ops=33076559 p=12 *)
Lemma bsim_12717_00 : halts (TM_from_str "1RB---_0RC0RD_1LD0LC_1LE0RG_1LF0LB_1LG1RC_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33076575). vm_cast_no_check (eq_refl (Some true)). Qed.
