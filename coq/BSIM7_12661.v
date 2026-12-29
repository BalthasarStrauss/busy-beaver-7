(* BSIM7_12661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96105036741827 ops=26340129 p=12 *)
Lemma bsim_12661_00 : halts (TM_from_str "1RB1RF_1RC0RG_1RD0LC_1LE0RE_1RA1LC_---0LD_1RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26340145). vm_cast_no_check (eq_refl (Some true)). Qed.
