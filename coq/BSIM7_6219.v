(* BSIM7_6219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475077376742 ops=37815317 p=12 *)
Lemma bsim_6219_00 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RB_0LA1RG_0LF1LA_1RG1RB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815333). vm_cast_no_check (eq_refl (Some true)). Qed.
