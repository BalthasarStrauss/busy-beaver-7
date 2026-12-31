(* SBC7_17486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17486_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17486_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_1LF0RB_1LD---_1LC0LF_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1LD_1RF0LB_1RD---_1RC0RF_1LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17486_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0RD_0LA0RB_1LF---_1RC0LD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0LD_0RA0LB_1RF---_1LC0RD_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17486_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_0RE---_0LB1LF_0LG0LF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA0RD_0LE---_0RB1RF_0RG0RF_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17486_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RB0LD_1LE---_1LF0LD_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LB0RD_1RE---_1RF0RD_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17486_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD0LD_1LE---_1LF0LD_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD0RD_1RE---_1RF0RD_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17486_06 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RA0LD_1LE1RC_1LF0LG_1LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0LA0RD_1RE1LC_1RF0RG_1RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_17486_07 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0RD_0RA1RE_1LF0RA_0LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1RA0LD_0LA1LE_1RF0LA_0RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17486_08 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RF0LD_0LE0LF_1RC1LD_0RB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_1LF0RD_0RE0RF_1LC1RD_0LB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C F D [1] [0] [0;1;1] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17486_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1LD_1LC0LF_0RC0RA_0LA0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA1RD_1RC0RF_0LC0LA_0RA0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17486_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_0LG0RB_1RF1LD_1RB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1LD_0RG0LB_1LF1RD_1LB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17486_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE1LG_0LC1LC_0LF0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE1RG_0RC1RC_0RF0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17486_12 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1LG_1LG1RE_0RF---_0RA1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RB1RG_1RG1LE_0LF---_0LA1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17486_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_---1LE_1LF0RA_0LA0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_---1RE_1RF0LA_0RA0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17486_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LE0LE_1LF0RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RE0RE_1RF0LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
