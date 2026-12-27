(* BSIM7_5824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=253089267949819 ops=33318377 p=11 *)
Lemma bsim_5824_00 : halts (TM_from_str "1RB1LD_0RC1RA_1RD1RF_0LE0RG_1LC1LE_0LG0LE_---0RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 33318393). vm_cast_no_check (eq_refl (Some true)). Qed.
