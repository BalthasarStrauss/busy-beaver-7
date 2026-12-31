(* BSIM7_16089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133448139343220 ops=20118596 p=12 *)
Lemma bsim_16089_00 : halts (TM_from_str "1RB1LB_1RC0RD_1LD0RE_1RF0LC_1LF---_0LG1RA_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20118612). vm_cast_no_check (eq_refl (Some true)). Qed.
