(* BSIM7_11057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4297907281144 ops=25959068 p=4 *)
Lemma bsim_11057_00 : halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_0RD0LE_1LA0RA_1RE1RA_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25959084). vm_cast_no_check (eq_refl (Some true)). Qed.
