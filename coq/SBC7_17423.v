(* SBC7_17423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17423_00 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LB_0RF0RA_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RB_0LF0LA_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17423_01 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RD1LD_1RA0LE_0LF0LB_1LD1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0LD1RD_1LA0RE_0RF0RB_1RD1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17423_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1LD_1RE1LF_1RG0LB_0LD0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1RD_1LE1RF_1LG0RB_0RD0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17423_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LE_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RE_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17423_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_17423_05 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1RF0LE_1RG0LD_1LG1RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1LF0RE_1LG0RD_1RG1LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17423_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RF_0LE0LD_1LC1LG_0RB0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LF_0RE0RD_1RC1RG_0LB0RA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17423_07 : ~halts (TM_from_str "1RB0RD_0LC0LD_1LD1RD_0LE1LD_1RG1LF_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RD_1RD1LD_0RE1RD_1LG1RF_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17423_08 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RF_0LE---_1LF0RE_1LG0RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LF_0RE---_1RF0LE_1RG0LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17423_09 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_0RB1LC_1LD1LF_1LG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_0LB1RC_1RD1RF_1RG0LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17423_10 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17423_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RG_1RF---_1LA0RD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LG_1LF---_1RA0LD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17423_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RF_1RC---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LF_1LC---_1LG1RF_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17423_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1LE_0RF---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1RE_0LF---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17423_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1LG_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
