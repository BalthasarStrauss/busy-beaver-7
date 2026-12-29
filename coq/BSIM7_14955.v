(* BSIM7_14955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61422917544492 ops=22623982 p=12 *)
Lemma bsim_14955_00 : halts (TM_from_str "1RB0RA_1LC1LF_0LD0LB_1RE0LE_1LF---_1LG1RA_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22623998). vm_cast_no_check (eq_refl (Some true)). Qed.
