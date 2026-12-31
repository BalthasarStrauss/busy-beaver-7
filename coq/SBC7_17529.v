(* SBC7_17529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17529_00 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE0RA_1LA1LF_1LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE0LA_1RA1RF_1RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17529_01 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_1RE1RG_---1LF_0LA0LG_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_1LE1LG_---1RF_0RA0RG_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17529_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LC_1RB1LF_0RD0RD_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RC_1LB1RF_0LD0LD_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17529_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LE1LD_0LC0LA_1LF0RG_0RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RE1RD_0RC0RA_1RF0LG_0LE---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17529_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_0RB0LF_0RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_0LB0RF_0LE0LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17529_05 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1LD_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1RD_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17529_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1RC_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1LC_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17529_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_1LE0LA_1LF0RG_0RE1RA_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_1RE0RA_1RF0LG_0LE1LA_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A D [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_17529_08 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RB1LD_0LE---_1LF1LB_0RA0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0LB1RD_0RE---_1RF1RB_0LA0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17529_09 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17529_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LB_0LF0LE_0LA1LD_0LG0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RB_0RF0RE_0RA1RD_0RG0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17529_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_1RB0LF_1LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_1LB0RF_1RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17529_12 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LB_1RC0LE_0LA0RF_0LC1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RB_1LC0RE_0RA0LF_0RC1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17529_13 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RF_1LE0LD_0LA0LG_1RB0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LF_1RE0RD_0RA0RG_1LB0LB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17529_14 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RF_1LE0LD_0LA0LG_1RB0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LF_1RE0RD_0RA0RG_1LB0LB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
