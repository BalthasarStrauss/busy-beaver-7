(* BSIM7_7829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177077563297181 ops=31911613 p=12 *)
Lemma bsim_7829_00 : halts (TM_from_str "1RB---_0RC0RF_1LD1RG_1LE1RD_1RA0LE_1RE1RD_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.
