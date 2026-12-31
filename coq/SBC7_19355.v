(* SBC7_19355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19355_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE0RD_1LA0RA_1RF0LG_1LF0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE0LD_1RA0LA_1LF0RG_1RF0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19355_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1LD_1RA1RG_1RD0RF_1LB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19355_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1LD_1RA1RG_1RD1RF_1LG---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19355_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_1LE1RB_0RD0LF_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_1RE1LB_0LD0RF_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19355_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_1LE1RB_0RD1LF_0LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_1RE1LB_0LD1RF_0RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19355_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_1LE1RB_0RD1LF_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_1RE1LB_0LD1RF_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19355_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LB0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RB0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19355_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LB0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RB0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19355_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LC0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RC0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19355_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LC0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RC0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19355_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19355_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19355_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF0RG_1LG0RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF0LG_1RG0LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19355_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1LE_1LG0RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1RE_1RG0LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19355_14 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG1RG_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG1LG_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
