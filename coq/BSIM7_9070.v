(* BSIM7_9070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67647935584 ops=21347390 p=12 *)
Lemma bsim_9070_00 : halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RB1RE_1LF0LG_1RC0LE_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21347406). vm_cast_no_check (eq_refl (Some true)). Qed.
