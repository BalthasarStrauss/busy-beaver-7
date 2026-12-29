(* BSIM7_2784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7384720266724 ops=23817010 p=9 *)
Lemma bsim_2784_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23817026). vm_cast_no_check (eq_refl (Some true)). Qed.
