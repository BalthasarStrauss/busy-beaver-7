(* BSIM7_6466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85798555582 ops=32214442 p=12 *)
Lemma bsim_6466_00 : halts (TM_from_str "1RB1RG_1LC1LF_0LD0LB_1RE1RB_1LF1RE_---1LG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32214458). vm_cast_no_check (eq_refl (Some true)). Qed.
