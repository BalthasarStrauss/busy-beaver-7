(* BSIM7_17417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7358826775986 ops=23946480 p=10 *)
Lemma bsim_17417_00 : halts (TM_from_str "1RB1LC_0LC0LC_1LA1LD_1RE0LF_1LB0RD_1RD1LG_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23946496). vm_cast_no_check (eq_refl (Some true)). Qed.
