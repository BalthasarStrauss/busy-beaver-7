(* BSIM7_10164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61307827616053 ops=35410854 p=12 *)
Lemma bsim_10164_00 : halts (TM_from_str "1RB1LC_1LC0LF_0LE1LD_1LB0LD_1RF0RE_1LG1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35410870). vm_cast_no_check (eq_refl (Some true)). Qed.
