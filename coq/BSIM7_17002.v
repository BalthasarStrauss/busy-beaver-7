(* BSIM7_17002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100765362827498 ops=23087408 p=12 *)
Lemma bsim_17002_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_0LE---_0RA0LF_1RA1LE_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23087424). vm_cast_no_check (eq_refl (Some true)). Qed.
