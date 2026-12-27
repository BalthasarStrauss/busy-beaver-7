(* BSIM7_10069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22022912662583 ops=21589998 p=12 *)
Lemma bsim_10069_00 : halts (TM_from_str "1RB1LC_0LB1RC_1RD0LC_1LA1RE_---1RF_0RG1RG_0RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21590014). vm_cast_no_check (eq_refl (Some true)). Qed.
