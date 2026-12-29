(* BSIM7_2494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906572979118 ops=17141432 p=12 *)
Lemma bsim_2494_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA0RD_---1LE_1LF0LC_0LG0LE_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141448). vm_cast_no_check (eq_refl (Some true)). Qed.
