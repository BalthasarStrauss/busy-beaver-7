(* BSIM7_3504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28576083812819 ops=25091950 p=12 *)
Lemma bsim_3504_00 : halts (TM_from_str "1RB0LA_1LC1RF_0LD1LC_1LE0RD_1LA0LG_1LD0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25091966). vm_cast_no_check (eq_refl (Some true)). Qed.
