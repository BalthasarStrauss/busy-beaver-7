(* BSIM7_10128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3309521668195 ops=30470108 p=8 *)
Lemma bsim_10128_00 : halts (TM_from_str "1RB0RC_1RC1LA_1LD0RE_0LE0LC_1RF0LG_1RC0RF_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30470124). vm_cast_no_check (eq_refl (Some true)). Qed.
