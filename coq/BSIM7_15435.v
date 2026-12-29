(* BSIM7_15435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146358189786784 ops=26477887 p=12 *)
Lemma bsim_15435_00 : halts (TM_from_str "1RB1LE_1LC0RB_0RE1LD_0LE---_1LF1RB_1LA0LG_0LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26477903). vm_cast_no_check (eq_refl (Some true)). Qed.
