(* BSIM7_16071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668928018 ops=23029703 p=12 *)
Lemma bsim_16071_00 : halts (TM_from_str "1RB1RD_1LC0RA_1LB1LD_1RE1LD_---1RF_0RC0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
