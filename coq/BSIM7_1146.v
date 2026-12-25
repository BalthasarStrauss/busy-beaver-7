(* BSIM7_1146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184795717284 ops=22159528 p=8 *)
Lemma bsim_1146_00 : halts (TM_from_str "1RB1LC_1LC---_1LA0LD_1LE0LG_1RF1LE_0RD1RG_1RC0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22159544). vm_cast_no_check (eq_refl (Some true)). Qed.
