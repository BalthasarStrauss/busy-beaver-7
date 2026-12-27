(* BSIM7_3326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=264868981999910 ops=38038095 p=12 *)
Lemma bsim_3326_00 : halts (TM_from_str "1RB0LD_1LC0RE_1LA0RD_1LC1LB_---1RF_1RD0RG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
