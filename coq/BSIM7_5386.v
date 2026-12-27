(* BSIM7_5386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40408320303788 ops=24360267 p=12 *)
Lemma bsim_5386_00 : halts (TM_from_str "1RB0RD_1LC1RC_0LA0RB_1LE0LF_1LA0LG_1LD0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24360283). vm_cast_no_check (eq_refl (Some true)). Qed.
