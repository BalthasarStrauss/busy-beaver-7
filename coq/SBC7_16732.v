(* SBC7_16732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16732_00 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RA_0LA1RE_0LF0LE_0RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16732_01 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RA_0LA1RE_0LF0LE_0RB1RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16732_02 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RE_0LE0RB_0RF1LF_0LA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LB_0RE---_1RF0LG_0LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LB_1RE0LG_0RF1RA_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_05 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LB_1RE0LG_1RF1RA_0LA---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_06 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LB_1RE0LG_1RF1RA_0LD---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16732_07 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LG1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16732_08 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RG1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LG1LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16732_09 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16732_10 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16732_11 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_1LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LB_0LE---_1RF0LG_0LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16732_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LB_0LE1RG_1RD0LF_1LE1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16732_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA---_0RG1RE_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
