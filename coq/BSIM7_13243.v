(* BSIM7_13243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73168737503 ops=37820531 p=9 *)
Lemma bsim_13243_00 : halts (TM_from_str "1RB1RE_0RC1RG_0RD0RC_1RE1LD_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37820547). vm_cast_no_check (eq_refl (Some true)). Qed.
