(* SBC7_17886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_00 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LA_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RA_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_01 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LA_1RE0RD_1LF0RA_1LB1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RA_1LE0LD_1RF0LA_1RB1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_02 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RF1LA_1RE0RD_1LF0RA_1LB1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0LF1RA_1LE0LD_1RF0LA_1RB1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17886_03 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF1LD_1LE---_1LF0LC_0RG0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LF1RD_1RE---_1RF0RC_0LG0RF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_04 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB0LC_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB0RC_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_05 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB0LC_0LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB0RC_0RG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_06 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB0LC_0LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB0RC_0RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_07 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_08 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_0LG1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_0RG1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_09 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_1LG1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_1RG1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17886_10 : ~halts (TM_from_str "1RB0RC_1LA0LF_1LE0RD_1RC1LD_---1LF_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1RE0LD_1LC1RD_---1RF_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_11 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LE1RD_1LE0RA_1LB0LF_0LE---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RE1LD_1RE0LA_1RB0RF_0RE---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17886_12 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LE1RD_1LE0RA_1LB0LF_0LE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RE1LD_1RE0LA_1RB0RF_0RE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_13 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LE1RD_1LE0RA_1LB1LF_0LE---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RE1LD_1RE0LA_1RB1RF_0RE---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17886_14 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LE1RD_1LE0RA_1LB1LF_0LE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RE1LD_1RE0LA_1RB1RF_0RE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
