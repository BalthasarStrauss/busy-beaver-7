(* SBC7_17478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17478_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RB_1LG1LE_0RB---_1RE0LA_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LB_1RG1RE_0LB---_1LE0RA_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17478_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RD_0LA1LE_0LF1LB_0LG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LD_0RA1RE_0RF1RB_0RG0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17478_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LA0LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RA0RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17478_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0RE_0LD0RG_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0LE_0RD0LG_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17478_04 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0RF_0LF1LE_0LG1LC_1LA1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0LF_0RF1RE_0RG1RC_1RA1LE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17478_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LB1LE_1LA0LF_0LG1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RB1RE_1RA0RF_0RG1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17478_06 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LB1LE_1LA0LF_1LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RB1RE_1RA0RF_1RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17478_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1RB_0LF1LE_1LF0LG_1LB0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA1LB_0RF1RE_1RF0RG_1RB0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_17478_08 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD0RF_1LE1LA_0RF0LG_1LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD0LF_1RE1RA_0LF0RG_1RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17478_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD0RG_1RA0LE_1LA1LF_1RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD0LG_1LA0RE_1RA1RF_1LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17478_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0RF_1LA0LC_0LF1RB_1LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0LF_1RA0RC_0RF1LB_1RD1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17478_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0RF_1LA0LC_0LF1RB_1LD1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0LF_1RA0RC_0RF1LB_1RD1LG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_17478_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LC1LC_1LD0RF_1RB1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RC1RC_1RD0LF_1LB1RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17478_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1LA0LA_1RF---_0RC1RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1RA0RA_1LF---_0LC1LG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17478_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LF1RD_0LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RF1LD_0RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
