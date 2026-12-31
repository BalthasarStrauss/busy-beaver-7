(* BSIM7_17961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33864327619347 ops=23708219 p=12 *)
Lemma bsim_17961_00 : halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RE1LD_0RF1LB_0RG1RB_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23708235). vm_cast_no_check (eq_refl (Some true)). Qed.
