(* BSIM7_3844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77540257966737 ops=28589434 p=12 *)
Lemma bsim_3844_00 : halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0RE0LG_1LC0RE_---1LB_1LE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28589450). vm_cast_no_check (eq_refl (Some true)). Qed.
