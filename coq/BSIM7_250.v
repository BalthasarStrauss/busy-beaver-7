(* BSIM7_250.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7825128885423 ops=28572997 p=12 *)
Lemma bsim_250_00 : halts (TM_from_str "1RB1LG_1RC---_0RD0RA_0RE1RA_0LE1LF_1RD1LF_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28573013). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79672569516778 ops=31509899 p=7 *)
Lemma bsim_250_01 : halts (TM_from_str "1RB0LF_1LB1RC_0RE1LD_1LA0RD_0LD0LD_0LC1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683542883692 ops=48110405 p=12 *)
Lemma bsim_250_02 : halts (TM_from_str "1RB0LC_1RC1RD_0LD---_0LE1LA_0LB0RF_1RG1LG_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
