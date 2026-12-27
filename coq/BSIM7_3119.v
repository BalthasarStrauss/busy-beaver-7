(* BSIM7_3119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85869532227 ops=37567378 p=12 *)
Lemma bsim_3119_00 : halts (TM_from_str "1RB0RF_1LC0RG_---1LD_1RD1LE_1LB1RA_1RA1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37567394). vm_cast_no_check (eq_refl (Some true)). Qed.
