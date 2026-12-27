(* BSIM7_9036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=235497384435586 ops=41408696 p=9 *)
Lemma bsim_9036_00 : halts (TM_from_str "1RB0RB_0RC1LC_1LD0RG_0RD1LE_1LF1LG_1RC0LF_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41408712). vm_cast_no_check (eq_refl (Some true)). Qed.
