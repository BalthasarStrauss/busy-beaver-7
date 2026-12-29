(* BSIM7_1760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74309077864 ops=4747937 p=12 *)
Lemma bsim_1760_00 : halts (TM_from_str "1RB1LA_1LC0RD_0LD0LB_1RE0LF_1RB0RE_0LG---_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4747953). vm_cast_no_check (eq_refl (Some true)). Qed.
