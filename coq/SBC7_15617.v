(* SBC7_15617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15617_00 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD1RE_1LE0LG_0LB0RF_0RC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_1RD1LE_1RE0RG_0RB0LF_0LC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_15617_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD0LA_1RE0RG_1RF1LG_---0RD_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD0RA_1LE0LG_1LF1RG_---0LD_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00 d1=01 d1a=011 *)
Lemma sbc7_15617_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB0RF_1LE0LG_1RC0RD_1LB0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LB0LF_1RE0RG_1LC0LD_1RB0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0] [0] [0;0] [0;1] [0;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15617_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_---0RE_0RF1RE_1LB1LC_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_---0LE_0LF1LE_1RB1RC_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15617_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_---0RE_0RF1RE_1LF1LC_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_---0LE_0LF1LE_1RF1RC_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15617_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_1LF0LE_0RD0RC_1RE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_1RF0RE_0LD0LC_1LE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15617_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_1RB1LE_1RF0LB_0RD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_1LB1RE_1LF0RB_0LD0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15617_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15617_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RG_1LF0LE_0RD---_1RG0LB_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LG_1RF0RE_0LD---_1LG0RB_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15617_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB---_0RF0LE_1RD0LB_0RG0RD_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB---_0LF0RE_1LD0RB_0LG0LD_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15617_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LG_---0RE_0RF1RE_1LB1LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB0RG_---0LE_0LF1LE_1RB1RF_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15617_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1RE0LB_0RF0LD_0RG0RE_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD---_1LE0RB_0LF0RD_0LG0LE_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15617_12 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RF_1LA0LB_1LG1RC_0RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0LF_1RA0RB_1RG1LC_0LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15617_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RF_1LA0LB_1LG1RC_0RE1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0LF_1RA0RB_1RG1LC_0LE1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15617_14 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RF_1LA0LB_1LG1RC_0RE1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0LF_1RA0RB_1RG1LC_0LE1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
