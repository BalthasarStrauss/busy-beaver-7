(* BSIM7_3363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220149413234070 ops=38549660 p=9 *)
Lemma bsim_3363_00 : halts (TM_from_str "1RB0LE_1LC0RC_1RD1LA_0LE1RG_0LA1RF_0RE0RA_---1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38549676). vm_cast_no_check (eq_refl (Some true)). Qed.
