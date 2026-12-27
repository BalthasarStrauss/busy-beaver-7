(* BSIM7_7043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48765194388719 ops=34415995 p=10 *)
Lemma bsim_7043_00 : halts (TM_from_str "1RB1RF_1LC---_0RG1RD_0RA0LE_1LD1LE_1RC0RF_1RE0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34416011). vm_cast_no_check (eq_refl (Some true)). Qed.
