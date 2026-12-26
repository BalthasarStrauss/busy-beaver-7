(* BSIM7_1749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42309525913102 ops=25769247 p=12 *)
Lemma bsim_1749_00 : halts (TM_from_str "1RB0LC_1LC---_1RD1LC_1RE1LA_1RA1RF_0RA1RG_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25769263). vm_cast_no_check (eq_refl (Some true)). Qed.
