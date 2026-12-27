(* BSIM7_9326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15907483976684 ops=41780036 p=12 *)
Lemma bsim_9326_00 : halts (TM_from_str "1RB0LB_1RC1LG_1LD0RB_1LE0LC_0LF1LC_0LA1LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41780052). vm_cast_no_check (eq_refl (Some true)). Qed.
