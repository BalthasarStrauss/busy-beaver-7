(* BSIM7_1045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=296160455580 ops=86370939 p=12 *)
Lemma bsim_1045_00 : halts (TM_from_str "1RB0LF_1LC0RC_0LD1LD_1RB1RE_0LA0RF_1RG1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86370955). vm_cast_no_check (eq_refl (Some true)). Qed.
