(* BSIM7_3708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22164100464215 ops=26378457 p=12 *)
Lemma bsim_3708_00 : halts (TM_from_str "1RB0RC_0RC0RG_1LD1RE_1LE0LD_1RA0RF_0RE0LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26378473). vm_cast_no_check (eq_refl (Some true)). Qed.
