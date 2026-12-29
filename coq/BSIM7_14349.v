(* BSIM7_14349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6526975237849 ops=23464731 p=8 *)
Lemma bsim_14349_00 : halts (TM_from_str "1RB1LE_1LC1RG_0RE1LD_0LC1LD_1RF1LE_---0RA_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.
