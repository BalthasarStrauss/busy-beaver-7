(* BSIM7_8097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52179110296171 ops=35348166 p=12 *)
Lemma bsim_8097_00 : halts (TM_from_str "1RB1LG_0RC1RA_1RD1LA_1LE0RB_0LF1LD_1LA0LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35348182). vm_cast_no_check (eq_refl (Some true)). Qed.
