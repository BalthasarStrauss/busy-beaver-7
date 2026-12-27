(* BSIM7_7193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639831511007 ops=34103007 p=7 *)
Lemma bsim_7193_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LB0LD_1LA0RD_0LF1LG_0RC1LD_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
