(* BSIM7_4355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51796036537254 ops=32293359 p=10 *)
Lemma bsim_4355_00 : halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LA_1RB1RE_0LG1LB_1LD1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32293375). vm_cast_no_check (eq_refl (Some true)). Qed.
