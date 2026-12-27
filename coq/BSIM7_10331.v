(* BSIM7_10331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=272384130537270 ops=44041252 p=9 *)
Lemma bsim_10331_00 : halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_0LE1LC_1RF1RG_0RA1RE_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44041268). vm_cast_no_check (eq_refl (Some true)). Qed.
