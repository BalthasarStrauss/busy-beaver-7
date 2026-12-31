(* SBC7_17520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17520_00 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RF_1RB0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LF_1LB0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17520_01 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RF_1RD0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LF_1LD0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17520_02 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RG_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LG_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17520_03 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RE0LD_1LE0RA_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1LE0RD_1RE0LA_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17520_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RA0LD_1LE---_1LF0LF_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LA0RD_1RE---_1RF0RF_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_17520_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_1RA1RF_1LC0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_1LA1LF_1RC0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17520_06 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0LF_0LC1RF_0RG0LA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0RF_0RC1LF_0LG0RA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17520_07 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LC_0RE1RD_0RG1RF_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RC_0LE1LD_0LG1LF_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17520_08 : ~halts (TM_from_str "1RB0LB_0LC0LE_1LA0RD_1LB1RB_0RF1RE_1RG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1RA0LD_1RB1LB_0LF1LE_1LG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17520_09 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF1LD_0LE0LA_1LF0RC_1LA1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF1RD_0RE0RA_1RF0LC_1RA1LE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17520_10 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LF1LD_1LE---_1LA1LB_0RG0RB_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RF1RD_1RE---_1RA1RB_0LG0LB_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17520_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD0LD_0RE1LG_1LB0RF_1LA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RD0RD_0LE1RG_1RB0LF_1RA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E C F [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17520_12 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LF1LD_1LE---_1LA1LB_0RF1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RF1RD_1RE---_1RA1RB_0LF1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17520_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_0RF1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_0LF1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_17520_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1LD_1RC1RE_0LC0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RB_1RF1RD_1LC1LE_0RC0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
