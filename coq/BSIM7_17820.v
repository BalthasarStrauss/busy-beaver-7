(* BSIM7_17820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62971891781 ops=23687874 p=12 *)
Lemma bsim_17820_00 : halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LB1LG_1RF1LE_---0RB_1LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23687890). vm_cast_no_check (eq_refl (Some true)). Qed.
