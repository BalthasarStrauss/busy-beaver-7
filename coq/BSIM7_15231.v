(* BSIM7_15231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64557396737914 ops=23736751 p=12 *)
Lemma bsim_15231_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LD0RE_1RG1LA_1RF1LB_0RC0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23736767). vm_cast_no_check (eq_refl (Some true)). Qed.
