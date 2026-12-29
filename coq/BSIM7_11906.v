(* BSIM7_11906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54480978951024 ops=34026885 p=12 *)
Lemma bsim_11906_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD0RA_0LE0LB_1LG1LF_0LC---_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34026901). vm_cast_no_check (eq_refl (Some true)). Qed.
