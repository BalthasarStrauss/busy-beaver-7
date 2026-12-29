(* SBC7_131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0LF_1LA0RF_0RB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0RB_1LA1RF_1LB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0RG_1LA0RF_0RB0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0RG_1LA1RF_0LD0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1LB_1LC0RF_0RB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1LF_1RF0RC_0RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_06 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RA_1LA0RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RE_1LA0RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_08 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RF_1LA0LD_0RG---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_09 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_131_10 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RE1LD_1RE1LF_1RA1RB_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LE1RD_1LE1RF_1LA1LB_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_131_11 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE---_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_12 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE0LA_1LD0RF_0RB1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_131_13 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE1RC_1LD0RF_0RB1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_131_14 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD0RB_1LA1RD_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
