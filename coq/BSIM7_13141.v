(* BSIM7_13141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35470070134710 ops=23442375 p=12 *)
Lemma bsim_13141_00 : halts (TM_from_str "1RB0LG_1RC0RF_1RD0RA_0RE---_1RF1RB_1RG0RE_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23442391). vm_cast_no_check (eq_refl (Some true)). Qed.
