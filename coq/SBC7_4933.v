(* SBC7_4933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4933_00 : ~halts (TM_from_str "1RB0RB_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4933_01 : ~halts (TM_from_str "1RB0RB_0LC0LE_1LG0LD_1LA0RF_1LB1RF_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1RG0RD_1RA0LF_1RB1LF_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4933_02 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RB1RD_1RE---_1LF0RC_1LG1LA_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4933_03 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD0RC_1LB0RE_1RC1LF_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4933_04 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RE1LD_1LA---_0RG1LF_0LB0LF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1LE1RD_1RA---_0LG1RF_0RB0RF_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4933_05 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RE1LD_1LA---_0RG1LF_0LB0LF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1LE1RD_1RA---_0LG1RF_0RB0RF_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_4933_06 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RF0RD_1RE0LB_1LC1RG_1LB0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_4933_07 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RF0RD_1RE0LB_1LC1RG_1LB1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_08 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LB1LF_1RA---_1LG0RC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RB1RF_1LA---_1RG0LC_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_09 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LB1LF_1RA0LA_1LE0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RB1RF_1LA0RA_1RE0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_10 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LB1LF_1RA0LA_1LE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RB1RF_1LA0RA_1RE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_11 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LE1LF_1RA0LA_1LE0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RE1RF_1LA0RA_1RE0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_12 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LE1LF_1RA0LA_1LE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RE1RF_1LA0RA_1RE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_13 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_0LE1LG_1RA0LA_1LE0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_0RE1RG_1LA0RA_1RE0LC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4933_14 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RG1LD_0LE1LF_1RA0LA_1LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LG1RD_0RE1RF_1LA0RA_1RE0LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
