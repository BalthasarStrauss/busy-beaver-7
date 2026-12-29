(* BSIM7_12596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64812893423628 ops=40874155 p=12 *)
Lemma bsim_12596_00 : halts (TM_from_str "1RB0RG_1RC0RE_0LD1RB_1RF1LC_0RC---_1LG0LF_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40874171). vm_cast_no_check (eq_refl (Some true)). Qed.
