(* BSIM7_3343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29034371639523 ops=38287878 p=12 *)
Lemma bsim_3343_00 : halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_1LC0LA_1RB1RE_1LG1RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38287894). vm_cast_no_check (eq_refl (Some true)). Qed.
