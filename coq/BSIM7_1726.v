(* BSIM7_1726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3221032874746 ops=25533841 p=12 *)
Lemma bsim_1726_00 : halts (TM_from_str "1RB1RG_1RC0RG_1RD---_1RE0RE_1LF1RD_1RA1LF_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25533857). vm_cast_no_check (eq_refl (Some true)). Qed.
