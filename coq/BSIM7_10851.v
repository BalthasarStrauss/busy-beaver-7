(* BSIM7_10851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75603004229952 ops=45606073 p=8 *)
Lemma bsim_10851_00 : halts (TM_from_str "1RB1LG_1LC1RE_0RF0LD_1LA1RB_0RB1RE_---1RA_0LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45606089). vm_cast_no_check (eq_refl (Some true)). Qed.
