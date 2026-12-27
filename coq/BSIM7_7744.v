(* BSIM7_7744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46808108128983 ops=29481607 p=12 *)
Lemma bsim_7744_00 : halts (TM_from_str "1RB0RE_0RC0LF_1LD0RB_1LA0LD_0RG0LC_1RF1RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29481623). vm_cast_no_check (eq_refl (Some true)). Qed.
