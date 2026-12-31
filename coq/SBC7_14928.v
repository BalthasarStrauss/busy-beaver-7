(* SBC7_14928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14928_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LA1LD_1LE1LA_0LB0LD_0LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RA1RD_1RE1RA_0RB0RD_0RG1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14928_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_1LG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_1RG1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14928_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LE0LD_1LB0RG_1RB1LG_0RA1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14928_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_0LB0RF_0RA---_1RG1RD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14928_04 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RF1LD_1LE0RE_0LB0LG_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LF1RD_1RE0LE_0RB0RG_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14928_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RG1LD_0RE0LB_---0RF_1RA0LC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LG1RD_0LE0RB_---0LF_1LA0RC_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14928_06 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RG1LD_1LE0RA_0RB0LG_0LC0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LG1RD_1RE0LA_0LB0RG_0RC0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14928_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LB0RD_1RA0LE_1LF1RC_1LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RB0LD_1LA0RE_1RF1LC_1RD0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14928_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD0LB_1LE1RF_1RD1LB_0LA1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD0RB_1RE1LF_1LD1RB_0RA1LF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_14928_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_0LE0LA_1RF1RF_0RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_0RE0RA_1LF1LF_0LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14928_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RE0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LE0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14928_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE1LD_0LB0LC_1RF---_1RA0LG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RE1RD_0RB0RC_1LF---_1LA0RG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14928_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE1LD_0RE0RB_1RB0LF_1LB---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_14928_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB1LB_1LD0RF_1RA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB1RB_1RD0LF_1LA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14928_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0RD_0RE0LE_1LB1RF_0RB1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
