(* BSIM7_1770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2119836521004 ops=5206775 p=12 *)
Lemma bsim_1770_00 : halts (TM_from_str "1RB1LE_0RC1RD_1LA0RG_1RC0LF_0RB1LD_0LA0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5206791). vm_cast_no_check (eq_refl (Some true)). Qed.
