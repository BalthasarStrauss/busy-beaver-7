(* BSIM7_1233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084108 ops=88784010 p=9 *)
Lemma bsim_1233_00 : halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RG---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
