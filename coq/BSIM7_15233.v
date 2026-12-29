(* BSIM7_15233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88630155864189 ops=24021996 p=12 *)
Lemma bsim_15233_00 : halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_0LA0RE_0RB1RD_0LB0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24022012). vm_cast_no_check (eq_refl (Some true)). Qed.
