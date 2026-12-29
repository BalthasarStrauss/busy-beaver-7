(* BSIM7_13800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69771918089861 ops=22003074 p=7 *)
Lemma bsim_13800_00 : halts (TM_from_str "1RB1RC_1RC0LA_1RD0LC_1LE0RF_1RB1LA_0RE1RG_0LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22003090). vm_cast_no_check (eq_refl (Some true)). Qed.
