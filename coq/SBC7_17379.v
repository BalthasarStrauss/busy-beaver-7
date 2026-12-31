(* SBC7_17379.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17379) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17379_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA0LE_0LD1LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA0RE_0RD1RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_17379_01 : ~halts (TM_from_str "1RB1LF_0LC0LE_0RG0RD_0RE0RC_0LF1LB_1LA---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_0LG0LD_0LE0LC_0RF1RB_1RA---_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17379_02 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LF0RD_1LE0LC_1RA0LD_1RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0RF0LD_1RE0RC_1LA0RD_1LA0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17379_03 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RC1RD_1RE0RC_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0LC1LD_1LE0LC_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17379_04 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LA0LD_1LA---_1RG1RF_0LC0RE_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RA0RD_1RA---_1LG1LF_0RC0LE_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17379_05 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RG_1LD1LE_0LF---_0LA0LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RC_0LD0LG_1RD1RE_0RF---_0RA0RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17379_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LF0RD_0LG0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RF0LD_0RG0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17379_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17379_08 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LD1LA_1LE1RA_0RF---_1LG1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RB_1RD1RA_1RE1LA_0LF---_1RG1LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17379_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE0RG_0LA0RA_1RE0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE0LG_0RA0LA_1LE0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17379_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_0LA1RB_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_0RA1LB_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17379_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1RB_0LA1RB_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1LB_0RA1LB_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17379_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB1LD_1RE---_1RB1LA_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB1RD_1LE---_1LB1RA_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_17379_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LF1LD_0LE0RG_1LB0RF_1RA1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_1RF1RD_0RE0LG_1RB0LF_1LA1LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17379_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LE0LD_1LA0LD_0RA0RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RE0RD_1RA0RD_0LA0LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
