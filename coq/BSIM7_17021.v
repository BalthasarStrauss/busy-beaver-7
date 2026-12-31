(* BSIM7_17021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113365707193226 ops=23533136 p=12 *)
Lemma bsim_17021_00 : halts (TM_from_str "1RB1RF_1RC0RE_1LD0RD_1LF0LE_1RA1LE_0RG0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23533152). vm_cast_no_check (eq_refl (Some true)). Qed.
