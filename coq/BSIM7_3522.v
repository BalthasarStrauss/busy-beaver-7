(* BSIM7_3522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25372942911 ops=27626600 p=8 *)
Lemma bsim_3522_00 : halts (TM_from_str "1RB0LC_1LB0RC_0RE1LD_1LA0LG_0LD0RF_1RE0RB_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27626616). vm_cast_no_check (eq_refl (Some true)). Qed.
