(* BSIM7_235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1108418253163 ops=81011668 p=6 *)
Lemma bsim_235_00 : halts (TM_from_str "1RB0LF_0RC0LB_1RD0LA_1RE0RF_1LC1RA_1LB1RG_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 81011684). vm_cast_no_check (eq_refl (Some true)). Qed.
