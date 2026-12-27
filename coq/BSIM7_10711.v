(* BSIM7_10711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=400764033321 ops=44877928 p=6 *)
Lemma bsim_10711_00 : halts (TM_from_str "1RB0LD_1RC0LB_1LA0RG_0RF0RE_1LA---_1LB0RD_0LA1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44877944). vm_cast_no_check (eq_refl (Some true)). Qed.
