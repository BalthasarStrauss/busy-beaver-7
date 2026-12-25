(* BSIM7_1443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18998459656151 ops=23532672 p=11 *)
Lemma bsim_1443_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LA0RB_0LG0LE_1LF1LE_1LC0LF_---1LE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23532688). vm_cast_no_check (eq_refl (Some true)). Qed.
