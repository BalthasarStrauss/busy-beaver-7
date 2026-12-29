(* BSIM7_13876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10320319623119 ops=20866271 p=12 *)
Lemma bsim_13876_00 : halts (TM_from_str "1RB---_1LB1LC_1LD0LA_0LE0RB_1RF1LC_0RG0RD_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20866287). vm_cast_no_check (eq_refl (Some true)). Qed.
