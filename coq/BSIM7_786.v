(* BSIM7_786.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245235127490 ops=43311801 p=12 *)
Lemma bsim_786_00 : halts (TM_from_str "1RB1LC_0LA0RG_1RD---_0LE1LD_0LF1RG_1LA1LG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43311817). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4203771827911 ops=43588813 p=5 *)
Lemma bsim_786_01 : halts (TM_from_str "1RB0RA_1RC0LB_0RD1RG_1RE1LE_1LB0RF_0LA1RF_---1RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 43588829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101571985733970 ops=43740786 p=12 *)
Lemma bsim_786_02 : halts (TM_from_str "1RB0RC_1LA0RE_1RE1LD_0LC0LD_1RF---_1RB1RG_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
