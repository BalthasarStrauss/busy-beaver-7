(* BSIM7_10380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41435493628 ops=44249953 p=9 *)
Lemma bsim_10380_00 : halts (TM_from_str "1RB---_0RC0LG_1RD0RC_1RE0RA_1RF0LD_1LB1RG_1RE0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44249969). vm_cast_no_check (eq_refl (Some true)). Qed.
