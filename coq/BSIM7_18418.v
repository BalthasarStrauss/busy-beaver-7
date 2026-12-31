(* BSIM7_18418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=231137959328564 ops=20551088 p=12 *)
Lemma bsim_18418_00 : halts (TM_from_str "1RB1LD_1LC0RD_1LA0LB_1LG0RE_0LF1LE_0RC0LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20551104). vm_cast_no_check (eq_refl (Some true)). Qed.
