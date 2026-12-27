(* BSIM7_4243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59160937357519 ops=31616930 p=10 *)
Lemma bsim_4243_00 : halts (TM_from_str "1RB---_0LC1LB_0LE1LD_1LA1LF_1RF0LC_1RG0LG_0RD0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31616946). vm_cast_no_check (eq_refl (Some true)). Qed.
