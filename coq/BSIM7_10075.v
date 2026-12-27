(* BSIM7_10075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52775843008570 ops=22229209 p=12 *)
Lemma bsim_10075_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0RG_0LB1LA_0RG0RF_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22229225). vm_cast_no_check (eq_refl (Some true)). Qed.
