(* SBC7_13419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_00 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1LF_1LE0LD_0LA0LD_0RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1RF_1RE0RD_0RA0RD_0LG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_01 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0LF_1LE0RG_0LA0LD_1RC---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0RF_1RE0LG_0RA0RD_1LC---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_02 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0LG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0RG_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RF_1LE0LG_0LA0LD_1RB1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE0RG_0RA0RD_1LB1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RG_1LE1LE_1LF0LE_0LA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LG_1RE1RE_1RF0RE_0RA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_05 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RG_1LE1LE_1LF0LE_0LA---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LG_1RE1RE_1RF0RE_0RA---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_06 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LF_1LE---_0LA0LD_1RC0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RF_1RE---_0RA0RD_1LC0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13419_07 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LF_1LE---_0LA0LD_1RF1LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RF_1RE---_0RA0RD_1LF1RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13419_08 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RB_1LB0RG_0LF1RB_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13419_09 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RD_1LB1LE_0LA1RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13419_10 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RD_1LB1RF_0LA1RG_1LE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13419_11 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RF_1LB0LF_0LA0LD_0RA0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13419_12 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RF_1LB1LF_0LA0LD_0RA0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13419_13 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RF_1LB1LF_0LA0LG_0RA0RC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13419_14 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB0LF_0LA0LD_1RG0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
