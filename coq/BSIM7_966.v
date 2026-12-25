(* BSIM7_966.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6142050318541 ops=25897037 p=8 *)
Lemma bsim_966_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RB1LD_0LE0LC_0RA1RB_1RG1RD_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25897053). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12394928894338 ops=26432345 p=6 *)
Lemma bsim_966_01 : halts (TM_from_str "1RB0RD_0LC0RA_1RA1LD_1LE0RF_0LB1LC_1RG1LB_---1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26432361). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96464946206657 ops=26511308 p=12 *)
Lemma bsim_966_02 : halts (TM_from_str "1RB0LG_0RC0RB_0RD1LF_1LE0RB_0LC---_1LA0LF_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26511324). vm_cast_no_check (eq_refl (Some true)). Qed.
