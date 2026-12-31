(* SBC7_17621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17621_00 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD0RB_1LE1LB_0LF1LA_---0LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD0LB_1RE1RB_0RF1RA_---0RD_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17621_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LA1LD_0RA0LF_0RE0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RA1RD_0LA0RF_0LE0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17621_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0LF_0LA0LB_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0RF_0RA0RB_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17621_03 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_0LA1LC_0RC0RA_1LC0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RE_0RA1RC_0LC0LA_1RC0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_17621_04 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_0LA1LD_0RC0RA_1LC0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RE_0RA1RD_0LC0LA_1RC0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17621_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LC_1RE0LB_---0RF_0RD1RA_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RG_1RD1RC_1LE0RB_---0LF_0LD1LA_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17621_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1RD_1LE0LG_1RG0LF_1LD1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_---1LD_1RE0RG_1LG0RF_1RD1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17621_07 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1LF1LE_1LG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1RF1RE_1RG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17621_08 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1RD1LF_1RD---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1LD1RF_1LD---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17621_09 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17621_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RC_1LE---_1LF0LD_0LA1LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0LC_1RE---_1RF0RD_0RA1RC_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17621_11 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LB_1LE0LG_1LA1LF_0RG0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD0RB_1RE0RG_1RA1RF_0LG0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17621_12 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LG_1LE0LD_1LA1LF_0RD0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD0RG_1RE0RD_1RA1RF_0LD0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17621_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LF_1LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RF_1RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17621_14 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_0LG1LF_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_0RG1RF_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
