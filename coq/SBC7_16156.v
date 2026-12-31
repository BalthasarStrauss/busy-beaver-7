(* SBC7_16156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16156_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LE_1LA0LB_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16156_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LE_1LA1RD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_16156_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LG_1LA1LB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16156_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_1LA---_0LF0LE_1LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16156_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_1LA1RF_1RA0LD_0RE---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16156_05 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD0RG_1RE0LE_0RF1LC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16156_06 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1LF_0LA0RG_1LD1RF_0RE1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1RF_0RA0LG_1RD1LF_0LE1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_07 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE0RG_1LF0LA_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE0LG_1RF0RA_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_08 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE0RG_1LF0LA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE0LG_1RF0RA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_09 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE0RG_1LF0LA_1LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE0LG_1RF0RA_1RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_10 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE0RG_1LF0LA_1RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE0LG_1RF0RA_1LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_11 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE1RE_1LF0LA_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE1LE_1RF0RA_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_12 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE1RE_1LF0LA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE1LE_1RF0RA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_13 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE1RE_1LF0LA_1LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE1LE_1RF0RA_1RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16156_14 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RA_1RE1RE_1LF0LA_1RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LA_1LE1LE_1RF0RA_1LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.
