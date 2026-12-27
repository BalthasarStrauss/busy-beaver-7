(* BSIM7_6015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26788861403609 ops=34869707 p=12 *)
Lemma bsim_6015_00 : halts (TM_from_str "1RB---_0RC0RF_1RD1RG_1LD1LE_0LF0LE_0RA0LG_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34869723). vm_cast_no_check (eq_refl (Some true)). Qed.
