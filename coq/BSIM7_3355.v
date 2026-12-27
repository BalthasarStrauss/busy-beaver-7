(* BSIM7_3355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=282161701605 ops=38462007 p=12 *)
Lemma bsim_3355_00 : halts (TM_from_str "1RB1RF_1LC1RC_1RG0LD_1LE0RD_0RA0LE_0RB---_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38462023). vm_cast_no_check (eq_refl (Some true)). Qed.
