(* BSIM7_7860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923294674629 ops=32743829 p=12 *)
Lemma bsim_7860_00 : halts (TM_from_str "1RB0RE_1LC0LA_1RE1LD_1LE1LF_1RA0LC_0RB1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743845). vm_cast_no_check (eq_refl (Some true)). Qed.
