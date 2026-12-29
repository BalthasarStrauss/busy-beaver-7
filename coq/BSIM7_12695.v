(* BSIM7_12695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48377387717138 ops=30000039 p=12 *)
Lemma bsim_12695_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1RD0LF_1LG---_0LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30000055). vm_cast_no_check (eq_refl (Some true)). Qed.
