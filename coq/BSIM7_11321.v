(* BSIM7_11321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=293248724429 ops=46826695 p=9 *)
Lemma bsim_11321_00 : halts (TM_from_str "1RB1RD_1RC0RF_1RD0RE_1LE1LC_1RF0LD_1RA0LG_---1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46826711). vm_cast_no_check (eq_refl (Some true)). Qed.
