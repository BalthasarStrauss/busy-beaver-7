(* BSIM7_13577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47889911558089 ops=20194810 p=12 *)
Lemma bsim_13577_00 : halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RE1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20194826). vm_cast_no_check (eq_refl (Some true)). Qed.
