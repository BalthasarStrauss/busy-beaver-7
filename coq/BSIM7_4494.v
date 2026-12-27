(* BSIM7_4494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1732099620296 ops=34245247 p=10 *)
Lemma bsim_4494_00 : halts (TM_from_str "1RB1RB_1RC0RA_1LD0RB_1LE0LC_0LF1LG_1LB---_1LD1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34245263). vm_cast_no_check (eq_refl (Some true)). Qed.
