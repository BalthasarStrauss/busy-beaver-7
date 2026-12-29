(* BSIM7_14971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15481446293046 ops=24609649 p=8 *)
Lemma bsim_14971_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LE0LA_1RB1RE_0LG0LC_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
