(* BSIM7_133.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222160316144 ops=86370939 p=12 *)
Lemma bsim_133_00 : halts (TM_from_str "1RB0LF_1LC0RC_0LA0LD_1RA1RE_0RE1LF_1RG1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86370955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1144097418430853 ops=95793292 p=12 *)
Lemma bsim_133_01 : halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LA1LE_1LA0LF_0RG---_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95793308). vm_cast_no_check (eq_refl (Some true)). Qed.
