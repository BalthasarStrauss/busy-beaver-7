(* BSIM7_1842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24107420932532 ops=26809797 p=12 *)
Lemma bsim_1842_00 : halts (TM_from_str "1RB0LE_1RC1RF_0RD0RC_1RE0RC_1LA0LE_1RG---_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26809813). vm_cast_no_check (eq_refl (Some true)). Qed.
