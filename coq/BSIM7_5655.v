(* BSIM7_5655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=511762808946828 ops=35714856 p=9 *)
Lemma bsim_5655_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LC1RD_0RA1RF_1RG---_0LB1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35714872). vm_cast_no_check (eq_refl (Some true)). Qed.
