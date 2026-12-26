(* BSIM7_1712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35883478194556 ops=25372839 p=10 *)
Lemma bsim_1712_00 : halts (TM_from_str "1RB0RA_0LC0RF_0LD1LC_1LE1LC_1LA0LG_0LE1RA_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25372855). vm_cast_no_check (eq_refl (Some true)). Qed.
