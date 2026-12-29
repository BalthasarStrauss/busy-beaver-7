(* BSIM7_13853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79409608396 ops=22728763 p=12 *)
Lemma bsim_13853_00 : halts (TM_from_str "1RB0LF_1LC1RG_1RD1LC_---1RE_0RA1RA_0RB1LA_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22728779). vm_cast_no_check (eq_refl (Some true)). Qed.
