(* BSIM7_10523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7447549152075 ops=44808295 p=12 *)
Lemma bsim_10523_00 : halts (TM_from_str "1RB1LD_1LC0RE_0LE1RA_0RB0LB_1RF0LG_1RB0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44808311). vm_cast_no_check (eq_refl (Some true)). Qed.
