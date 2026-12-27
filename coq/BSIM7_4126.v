(* BSIM7_4126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12874510248267 ops=34717563 p=12 *)
Lemma bsim_4126_00 : halts (TM_from_str "1RB0RA_0RC0LA_1RD1RA_1LE---_1LC1LF_0LG0LD_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34717579). vm_cast_no_check (eq_refl (Some true)). Qed.
