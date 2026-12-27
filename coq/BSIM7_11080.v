(* BSIM7_11080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55583287647 ops=29586264 p=12 *)
Lemma bsim_11080_00 : halts (TM_from_str "1RB1LE_0RC1RE_1LD1RA_0LA0LG_1RA1RF_---0LD_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29586280). vm_cast_no_check (eq_refl (Some true)). Qed.
