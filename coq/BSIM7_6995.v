(* BSIM7_6995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145556587435 ops=29158968 p=12 *)
Lemma bsim_6995_00 : halts (TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RG0RC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158984). vm_cast_no_check (eq_refl (Some true)). Qed.
