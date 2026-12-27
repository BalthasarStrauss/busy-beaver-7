(* BSIM7_11005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=614404937153938 ops=46516762 p=12 *)
Lemma bsim_11005_00 : halts (TM_from_str "1RB0LD_1LC0RB_1RD1RB_1LG0RE_1LF0LG_0LA---_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46516778). vm_cast_no_check (eq_refl (Some true)). Qed.
