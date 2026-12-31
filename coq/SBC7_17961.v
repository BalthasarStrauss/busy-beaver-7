(* SBC7_17961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_17961_00 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_17961_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0RG_1LE1RA_0LG0LF_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0LG_1RE1LA_0RG0RF_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17961_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RF_1RB0LE_1LA0LE_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17961_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RG_0LA1LE_0RA0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17961_04 : ~halts (TM_from_str "1RB0LD_0LB0LC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17961_05 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17961_06 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17961_07 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD0RD_0LF0LE_0RF---_1RG1LC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD0LD_0RF0RE_0LF---_1LG1RC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17961_08 : ~halts (TM_from_str "1RB0LD_0LC---_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17961_09 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1LD_1LE0RG_0RE1LB_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF1RD_1RE0LG_0LE1RB_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17961_10 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RE1LD_1LB1RF_0RD1LA_0RD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RF_1LE1RD_1RB1LF_0LD1RA_0LD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17961_11 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RF1LD_1LE0RB_0LC0LF_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LF1RD_1RE0LB_0RC0RF_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17961_12 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RF1LD_1LE0RB_0LC1LB_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LF1RD_1RE0LB_0RC1RB_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17961_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1LA_1LE1RF_1LA0LA_0LG0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_---1RA_1RE1LF_1RA0RA_0RG0LG_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17961_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1LA_1LE1RF_1LA0LA_0LG1RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_---1RA_1RE1LF_1RA0RA_0RG1LG_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
