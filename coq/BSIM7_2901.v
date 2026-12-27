(* BSIM7_2901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12250077315120 ops=36469354 p=10 *)
Lemma bsim_2901_00 : halts (TM_from_str "1RB1LB_1RC0LC_0LD0RE_1LF1LC_1RG1RD_0LA1LC_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36469370). vm_cast_no_check (eq_refl (Some true)). Qed.
