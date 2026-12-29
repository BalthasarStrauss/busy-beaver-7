(* BSIM7_14174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648629791185 ops=24253271 p=12 *)
Lemma bsim_14174_00 : halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LD0LE_1LA1LG_1RD---_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24253287). vm_cast_no_check (eq_refl (Some true)). Qed.
