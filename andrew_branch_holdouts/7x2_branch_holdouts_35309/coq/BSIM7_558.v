(* BSIM7_558.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17766532149 ops=1122601 p=4 *)
Lemma bsim_558_00 : halts (TM_from_str "1RB0RE_1LC---_1RG0RD_1RC1LE_1RE0LF_0LG1LD_1RA1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1122617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17766531729 ops=1122601 p=4 *)
Lemma bsim_558_01 : halts (TM_from_str "1RB0RG_0LC---_0LF1LD_1RE1LG_1RF0RD_1RA1RD_1RG0LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1122617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=206161839065 ops=1123347 p=12 *)
Lemma bsim_558_02 : halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LB_0RF0RG_0RA0RD_0RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1123363). vm_cast_no_check (eq_refl (Some true)). Qed.
