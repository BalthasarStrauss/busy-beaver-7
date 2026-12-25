(* BSIM7_192.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=250982267244872 ops=86797325 p=12 *)
Lemma bsim_192_00 : halts (TM_from_str "1RB---_0RC1RE_1RD1RA_1RE1LF_1LD1RG_1RB0LD_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86797341). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=186371842613 ops=96607462 p=12 *)
Lemma bsim_192_01 : halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_1RE0LF_---1RD_1RB0LG_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96607478). vm_cast_no_check (eq_refl (Some true)). Qed.
