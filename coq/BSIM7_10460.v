(* BSIM7_10460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4215062992804 ops=44607392 p=3 *)
Lemma bsim_10460_00 : halts (TM_from_str "1RB0LC_0RC0LE_1LD0LB_1LA1LG_1RF1RE_1LC0RE_---1LB") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 44607408). vm_cast_no_check (eq_refl (Some true)). Qed.
