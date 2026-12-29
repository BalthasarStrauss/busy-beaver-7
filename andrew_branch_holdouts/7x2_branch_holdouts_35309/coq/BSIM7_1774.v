(* BSIM7_1774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1414043506437 ops=5536243 p=12 *)
Lemma bsim_1774_00 : halts (TM_from_str "1RB0LE_0RC0LD_0RD1RB_0LE1RG_1LF1LE_0LA0LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5536259). vm_cast_no_check (eq_refl (Some true)). Qed.
