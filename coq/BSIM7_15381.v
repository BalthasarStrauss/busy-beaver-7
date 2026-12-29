(* BSIM7_15381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139610739994583 ops=20980983 p=12 *)
Lemma bsim_15381_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LF1LD_0LE1LA_0RF0LC_1RB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20980999). vm_cast_no_check (eq_refl (Some true)). Qed.
