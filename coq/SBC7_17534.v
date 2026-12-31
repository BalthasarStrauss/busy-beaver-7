(* SBC7_17534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17534_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1LD_1LE0RA_1LA1LG_1RB1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA1RD_1RE0LA_1RA1RG_1LB1RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LD_1LE1LE_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RD_1RE1RE_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17534_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RB1LD_1LE1LG_0LB1RF_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LB1RD_1RE1RG_0RB1LF_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17534_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_0LE0LC_1LA1LC_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_0RE0RC_1RA1RC_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17534_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_1LE0LC_1LA0RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_1RE0RC_1RA0LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17534_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LB_0LB1LE_0LF0LE_0RA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RB_0RB1RE_0RF0RE_0LA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17534_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RG1LD_1LE1LC_1LA0RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LG1RD_1RE1RC_1RA0LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_08 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RC_0RC---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LC_0LC---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17534_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_1LG1LE_1RF0RD_1LA0RE_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_1RG1RE_1LF0LD_1RA0LE_0LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_1LF1LB_1RC1LB_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_1RF1RB_1LC1RB_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_1RC0LF_0RA1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_1LC0RF_0LA1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17534_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_0RC0RB_1LF1LG_1LC1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_0LC0LB_1RF1RG_1RC1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17534_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RB0LE_1LD0LF_0LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LG_1LB0RE_1RD0RF_0RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17534_14 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_0RC---_1RC1LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_0LC---_1LC1RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
