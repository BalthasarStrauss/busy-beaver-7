(* BSIM7_15801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36364564018458 ops=25054738 p=12 *)
Lemma bsim_15801_00 : halts (TM_from_str "1RB0RF_1LC0RD_1RF1LD_1LE0LG_0LB0LA_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25054754). vm_cast_no_check (eq_refl (Some true)). Qed.
