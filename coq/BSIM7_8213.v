(* BSIM7_8213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290339891447695 ops=38406156 p=12 *)
Lemma bsim_8213_00 : halts (TM_from_str "1RB0LC_0RC0LG_1RD0RE_0RE1LE_1LF0RA_1LG---_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38406172). vm_cast_no_check (eq_refl (Some true)). Qed.
