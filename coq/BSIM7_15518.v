(* BSIM7_15518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54130597986 ops=26679630 p=12 *)
Lemma bsim_15518_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1RA0LE_1RB1LD_1RA1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26679646). vm_cast_no_check (eq_refl (Some true)). Qed.
