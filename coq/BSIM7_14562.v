(* BSIM7_14562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101971958531857 ops=25386681 p=12 *)
Lemma bsim_14562_00 : halts (TM_from_str "1RB0LB_0LC1LA_0LA1RD_1RE0RD_0LF1RD_---1LG_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25386697). vm_cast_no_check (eq_refl (Some true)). Qed.
