(* BSIM7_2686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15311588193934 ops=23002859 p=12 *)
Lemma bsim_2686_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RF0LD_0RE1LC_1LB1RG_---1LG_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23002875). vm_cast_no_check (eq_refl (Some true)). Qed.
