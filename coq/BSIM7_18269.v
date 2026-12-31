(* BSIM7_18269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86758238268309 ops=20815860 p=12 *)
Lemma bsim_18269_00 : halts (TM_from_str "1RB0RA_1LC1LD_1RA0LB_1LG1LE_0LF---_0RC0LC_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20815876). vm_cast_no_check (eq_refl (Some true)). Qed.
