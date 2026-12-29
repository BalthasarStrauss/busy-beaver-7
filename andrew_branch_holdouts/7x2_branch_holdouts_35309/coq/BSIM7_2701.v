(* BSIM7_2701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21001370422 ops=20867071 p=8 *)
Lemma bsim_2701_00 : halts (TM_from_str "1RB---_1LC0LB_0RD0LB_0LA1RE_0RF0LF_1RC0RG_1RF0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20867087). vm_cast_no_check (eq_refl (Some true)). Qed.
