(* SBC7_17890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17890_00 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB1LC_1LG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB1RC_1RG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17890_01 : ~halts (TM_from_str "1RB0RC_1LA1LF_0RF1RD_1LE0RA_1LB0LC_0LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0LF1LD_1RE0LA_1RB0RC_0RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17890_02 : ~halts (TM_from_str "1RB0RC_1LA1LF_0RF1RD_1LE0RA_1LB0LC_0LG1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0LF1LD_1RE0LA_1RB0RC_0RG1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17890_03 : ~halts (TM_from_str "1RB0RC_1LA1LF_1LB0LD_1RE0LE_1RF---_1LG0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_1RB0RD_1LE0RE_1LF---_1RG0LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17890_04 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LA0RD_1LE1RA_0LF0LE_1LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RA0LD_1RE1LA_0RF0RE_1RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_17890_05 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LA0RD_1LE1RA_1LF0LE_1LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RA0LD_1RE1LA_1RF0RE_1RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17890_06 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE1RA_1LB1LF_0LE0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE1LA_1RB1RF_0RE0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17890_07 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RD1RC_1LD1LE_0LA0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LD1LC_1RD1RE_0RA0RF_1RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17890_08 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RE1RD_1LE0RA_1LB1LF_0LE---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LE1LD_1RE0LA_1RB1RF_0RE---_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17890_09 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RG1RD_1LE0RA_1LB0LF_0LE---_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LG1LD_1RE0LA_1RB0RF_0RE---_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17890_10 : ~halts (TM_from_str "1RB0RC_1LA1LG_1LE1RD_1LE1RA_1LB1LF_0LE0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1RE1LD_1RE1LA_1RB1RF_0RE0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17890_11 : ~halts (TM_from_str "1RB0RC_1LA1LG_1RB0RD_1LE1RA_0LF0LE_0LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1LB0LD_1RE1LA_0RF0RE_0RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_17890_12 : ~halts (TM_from_str "1RB0RC_1LA1LG_1RB0RD_1LE1RA_1LF0LE_1LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1LB0LD_1RE1LA_1RF0RE_1RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17890_13 : ~halts (TM_from_str "1RB0RC_1LA1LG_1RG0RD_1LE1RA_0LF0LE_0LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1LG0LD_1RE1LA_0RF0RE_0RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17890_14 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA0RD_1RE0LF_1LD0LG_1LE---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LA0LD_1LE0RF_1RD0RG_1RE---_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.
