(* SBC7_13510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13510_00 : ~halts (TM_from_str "1RB0LC_1LB0LC_1LD0RE_1LE0LG_1RF0LC_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0RC_1RD0LE_1RE0RG_1LF0RC_1RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_13510_01 : ~halts (TM_from_str "1RB0LC_1LB0RA_0LD1RG_1LE0RE_0RF0LG_1RD1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LA_0RD1LG_1RE0LE_0LF0RG_1LD1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C G [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13510_02 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LD1RD_0RE0LG_1RF0LB_1LD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RD1LD_0LE0RG_1LF0RB_1RD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13510_03 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RF1LD_0LE0RB_1RC0RG_0LA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13510_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RF1LD_0LE0RC_1RF1LG_1RG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D G C [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13510_05 : ~halts (TM_from_str "1RB0LC_1LB0RC_1LE1RD_1LA1LF_1LF0LG_1LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_1RE1LD_1RA1RF_1RF0RG_1RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13510_06 : ~halts (TM_from_str "1RB0LC_1LB0RC_1LF1RD_0RE1RC_1LA0RG_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13510_07 : ~halts (TM_from_str "1RB0LC_1LB0RC_1LG1RD_0LD0RE_0RF---_0LG1LA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_1RG1LD_0RD0LE_0LF---_0RG1RA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13510_08 : ~halts (TM_from_str "1RB0LC_1LB0RC_1RE0LD_1LC1LA_1RG0RF_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13510_09 : ~halts (TM_from_str "1RB0LC_1LB1LA_0RD0LG_1LE0RE_0LF0RE_1RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0LD0RG_1RE0LE_0RF0LE_1LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13510_10 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_0LE1RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_0RE1LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13510_11 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_0LE1RA_1LC0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_0RE1LA_1RC0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13510_12 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_0LE1RA_1LC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_0RE1LA_1RC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13510_13 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_0LF1RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_0RF1LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13510_14 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_1RB1RA_1LC0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_1LB1LA_1RC0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
