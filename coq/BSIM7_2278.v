(* BSIM7_2278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209273422940213 ops=31911613 p=12 *)
Lemma bsim_2278_00 : halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1RD_1RA0LE_0LD0RG_1RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.
