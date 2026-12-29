(* BSIM7_14978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33544932307856 ops=25591736 p=12 *)
Lemma bsim_14978_00 : halts (TM_from_str "1RB1RA_0LC0RE_1LD0LB_1RA1LC_1RF1RE_0RB0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25591752). vm_cast_no_check (eq_refl (Some true)). Qed.
