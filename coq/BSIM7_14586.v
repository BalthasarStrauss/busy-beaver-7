(* BSIM7_14586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42196172863012 ops=22455463 p=12 *)
Lemma bsim_14586_00 : halts (TM_from_str "1RB0LA_0LC0LD_---1LA_0RF1RE_1RD0RE_1LB1RG_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22455479). vm_cast_no_check (eq_refl (Some true)). Qed.
