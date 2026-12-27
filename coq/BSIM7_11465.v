(* BSIM7_11465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26500168820777 ops=47457029 p=12 *)
Lemma bsim_11465_00 : halts (TM_from_str "1RB0LC_1RC0RE_0LD1RG_1LE1LD_0LF0RD_0RA1RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47457045). vm_cast_no_check (eq_refl (Some true)). Qed.
