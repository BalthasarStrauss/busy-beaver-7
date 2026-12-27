(* BSIM7_8471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1123796262621 ops=40033593 p=9 *)
Lemma bsim_8471_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD1RF_1LE0LD_1LA1LD_0RA0RB_---1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40033609). vm_cast_no_check (eq_refl (Some true)). Qed.
