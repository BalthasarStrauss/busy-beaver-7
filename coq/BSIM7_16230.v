(* BSIM7_16230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139610739994583 ops=20980983 p=12 *)
Lemma bsim_16230_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LA1LD_0LE1LF_0RF0LC_1RB0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20980999). vm_cast_no_check (eq_refl (Some true)). Qed.
