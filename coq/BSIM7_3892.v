(* BSIM7_3892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30584520251041 ops=20429329 p=10 *)
Lemma bsim_3892_00 : halts (TM_from_str "1RB0LG_1LC0LD_1LA1LB_1LC1LE_1RF0LA_0RD0RF_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20429345). vm_cast_no_check (eq_refl (Some true)). Qed.
