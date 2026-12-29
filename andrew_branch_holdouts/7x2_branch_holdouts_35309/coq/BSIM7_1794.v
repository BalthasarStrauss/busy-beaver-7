(* BSIM7_1794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10361901082 ops=5778593 p=6 *)
Lemma bsim_1794_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_0LC0RD_1RD---_1LG1LC_0LB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 5778609). vm_cast_no_check (eq_refl (Some true)). Qed.
