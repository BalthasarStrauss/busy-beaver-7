(* BSIM7_2515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171387879974964 ops=34578569 p=12 *)
Lemma bsim_2515_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RF1LA_1LA1RE_0RC1LF_0LB0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34578585). vm_cast_no_check (eq_refl (Some true)). Qed.
