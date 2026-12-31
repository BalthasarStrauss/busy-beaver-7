(* BSIM7_17624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19683381858985 ops=20833914 p=10 *)
Lemma bsim_17624_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RF_1RB0LE_0LA1LD_0LG1LD_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20833930). vm_cast_no_check (eq_refl (Some true)). Qed.
