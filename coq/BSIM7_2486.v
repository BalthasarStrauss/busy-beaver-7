(* BSIM7_2486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21347410978 ops=34277381 p=12 *)
Lemma bsim_2486_00 : halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1LE0LB_0LF1LA_1LA1LD_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34277397). vm_cast_no_check (eq_refl (Some true)). Qed.
