(* BSIM7_14177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78067106255 ops=24267821 p=12 *)
Lemma bsim_14177_00 : halts (TM_from_str "1RB1LA_0LC1RE_1LA1RD_1RC0LF_0RG1LD_1RB1LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24267837). vm_cast_no_check (eq_refl (Some true)). Qed.
