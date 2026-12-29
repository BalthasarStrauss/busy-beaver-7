(* BSIM7_12340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101991607286080 ops=30529696 p=12 *)
Lemma bsim_12340_00 : halts (TM_from_str "1RB1RD_1RC0LC_1LD1RF_0RF0LE_0LD1LA_0RB1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30529712). vm_cast_no_check (eq_refl (Some true)). Qed.
