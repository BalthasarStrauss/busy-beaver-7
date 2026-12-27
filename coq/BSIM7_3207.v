(* BSIM7_3207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61027438790567 ops=24807272 p=10 *)
Lemma bsim_3207_00 : halts (TM_from_str "1RB1LC_0LA1RD_0LD1LB_1RE0LC_1RF0RD_1RG0RD_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807288). vm_cast_no_check (eq_refl (Some true)). Qed.
