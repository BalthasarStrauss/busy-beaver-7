(* SBC7_19892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19892_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19892_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LD_0RF1RD_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RD_0LF1LD_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19892_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0RF_0RA0RG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0LF_0LA0LG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19892_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0RF_0RA1RG_1RB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0LF_0LA1LG_1LB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19892_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA---_1RF1RB_0LC0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA---_1LF1LB_0RC0RG_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19892_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA---_1RF1RB_0LC1LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA---_1LF1LB_0RC1RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19892_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA0RE_1RC1RB_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA0LE_1LC1LB_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19892_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LB_1LA0LG_1RG0RA_1LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RB_1RA0RG_1LG0LA_1RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19892_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19892_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE1RA_1RA1RA_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE1LA_1LA1LA_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19892_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RD0RA_1RA1RG_0LC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19892_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_1RB0LE_1RF0RA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RC_1LB0RE_1LF0LA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19892_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_1RB0LG_1RG0RA_0LC---_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RC_1LB0RG_1LG0LA_0RC---_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19892_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19892_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
