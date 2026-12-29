(* BSIM7_14325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26655596870849 ops=21309489 p=10 *)
Lemma bsim_14325_00 : halts (TM_from_str "1RB0LG_0LC0LA_1LE1RD_0RC0RD_1LF0LB_0LA1LC_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309505). vm_cast_no_check (eq_refl (Some true)). Qed.
