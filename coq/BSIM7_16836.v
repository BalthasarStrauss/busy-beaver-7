(* BSIM7_16836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32037302148334 ops=23084827 p=12 *)
Lemma bsim_16836_00 : halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_0LB0RA_1RF---_0LG0RF_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23084843). vm_cast_no_check (eq_refl (Some true)). Qed.
