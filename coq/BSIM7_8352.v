(* BSIM7_8352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33233049489174 ops=39208807 p=12 *)
Lemma bsim_8352_00 : halts (TM_from_str "1RB0LF_1RC0RF_0LD0RB_1LE1LD_0LA0LD_0LA0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39208823). vm_cast_no_check (eq_refl (Some true)). Qed.
