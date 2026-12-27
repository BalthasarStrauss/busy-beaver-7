(* BSIM7_10599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100915916052 ops=28032346 p=6 *)
Lemma bsim_10599_00 : halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1LE0RB_0LF0LD_1RF1RG_1LB0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28032362). vm_cast_no_check (eq_refl (Some true)). Qed.
