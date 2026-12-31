(* BSIM7_17387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90432348876 ops=20596301 p=12 *)
Lemma bsim_17387_00 : halts (TM_from_str "1RB1RF_1RC0RF_1LD0RG_1LF0LE_0RF0RE_1RA0LC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20596317). vm_cast_no_check (eq_refl (Some true)). Qed.
