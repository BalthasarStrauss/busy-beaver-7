(* BSIM7_8920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=271417424300854 ops=41070469 p=12 *)
Lemma bsim_8920_00 : halts (TM_from_str "1RB0LC_1LC1RC_1RG0LD_1RE0RA_0LF---_0LC1LF_1LG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41070485). vm_cast_no_check (eq_refl (Some true)). Qed.
