(* BSIM7_2763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106163849266766 ops=32355793 p=10 *)
Lemma bsim_2763_00 : halts (TM_from_str "1RB1LF_0LC1LD_---1LD_0LE0RG_1RF1LB_1LA0RB_0RD1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32355809). vm_cast_no_check (eq_refl (Some true)). Qed.
