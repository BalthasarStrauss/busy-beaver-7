(* BSIM7_8963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205221197153 ops=41214554 p=9 *)
Lemma bsim_8963_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LE0LD_0RC0LG_1LA1LD_0RB1RA_1LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41214570). vm_cast_no_check (eq_refl (Some true)). Qed.
