(* BSIM7_5180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225371391583405 ops=31911613 p=12 *)
Lemma bsim_5180_00 : halts (TM_from_str "1RB---_0RC1LC_1LD1RD_0LE0RE_1RG1RF_1LG1RF_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.
