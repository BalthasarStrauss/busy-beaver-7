(* BSIM7_10062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181757801734 ops=20942614 p=10 *)
Lemma bsim_10062_00 : halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_0LE1LC_1RF0LG_0RF1LA_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20942630). vm_cast_no_check (eq_refl (Some true)). Qed.
