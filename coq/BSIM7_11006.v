(* BSIM7_11006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3753567607867 ops=46531559 p=12 *)
Lemma bsim_11006_00 : halts (TM_from_str "1RB1LC_1LC1RD_0LE0RB_0RB0RE_1LA1LF_0LA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46531575). vm_cast_no_check (eq_refl (Some true)). Qed.
