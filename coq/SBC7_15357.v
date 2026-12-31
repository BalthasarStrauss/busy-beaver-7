(* SBC7_15357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15357_00 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LF0RD_1RG1RE_1LF1RB_0RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RC_0RF0LD_1LG1LE_1RF1LB_0LG0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15357_01 : ~halts (TM_from_str "1RB1LB_1LC0LC_0RF0RD_0LE1RD_1LG1RC_1LG1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15357_02 : ~halts (TM_from_str "1RB1LB_1LC0LD_0LD0RA_1RE0LF_1RA0RF_1RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RD_0RD0LA_1LE0RF_1LA0LF_1LG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15357_03 : ~halts (TM_from_str "1RB1LB_1LC0LD_0RA0RD_1LG1RE_1RF---_1RG0LA_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15357_04 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RA0RA_1RE0LF_1RA0RF_1RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RD_1LA0LA_1LE0RF_1LA0LF_1LG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15357_05 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RA1LC_1RE0LF_1RA0RF_1RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RD_1LA1RC_1LE0RF_1LA0LF_1LG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15357_06 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LD1LC_1RA0LA_1RF0LG_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_1RD1RC_1LA0RA_1LF0RG_1LG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15357_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1LB_0RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15357_08 : ~halts (TM_from_str "1RB1LB_1LC0LF_---1LD_1LE1LB_1RA0LG_1RE0RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_---1RD_1RE1RB_1LA0RG_1LE0LF_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_15357_09 : ~halts (TM_from_str "1RB1LB_1LC0LF_0LE0RD_0RB1RD_---1LA_1RA0LG_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [0;1] [1] [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15357_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RE_1LA0RF_1RC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LE_1RA0LF_1LC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15357_11 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD1RC_1LE0RG_0LA---_1RB1LE_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15357_12 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15357_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15357_14 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
