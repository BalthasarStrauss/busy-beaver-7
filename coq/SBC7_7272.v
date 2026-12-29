(* SBC7_7272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7272_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7272_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7272_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7272_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7272_04 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7272_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1LF_1LE1RB_0LA0LE_0LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1RF_1RE1LB_0RA0RE_0RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7272_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1LF_1LE1RB_1LA0LE_0LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1RF_1RE1LB_1RA0RE_0RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7272_07 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1LA_0RE0LF_1LF0RA_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_0RD1RA_0LE0RF_1RF0LA_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7272_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1RF_1LE0RB_1RC0LA_1RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7272_09 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD1RG_1RE0RC_0LF1RB_0LA1LB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7272_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD1RG_1RE0RC_0LF1RB_0LA1RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7272_11 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7272_12 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7272_13 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7272_14 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
