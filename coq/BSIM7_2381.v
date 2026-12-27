(* BSIM7_2381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37760783981476 ops=33033863 p=12 *)
Lemma bsim_2381_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE0LF_0LA1LE_0LG---_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33033879). vm_cast_no_check (eq_refl (Some true)). Qed.
