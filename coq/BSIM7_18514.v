(* BSIM7_18514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100193334468338 ops=23445663 p=12 *)
Lemma bsim_18514_00 : halts (TM_from_str "1RB1RF_1RC1RG_1RD0RF_0LD1LE_0LF1LC_1RA0LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23445679). vm_cast_no_check (eq_refl (Some true)). Qed.
