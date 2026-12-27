(* BSIM7_10586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5983086182366 ops=26019465 p=8 *)
Lemma bsim_10586_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_0RC1LE_0LD1LE_---0RA_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26019481). vm_cast_no_check (eq_refl (Some true)). Qed.
