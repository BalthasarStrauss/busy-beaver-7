(* SBC7_20107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20107_00 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD0LD_0RA1LE_0LC0RF_1LE0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20107_01 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD0LD_0RA1LE_0LC0RF_1LF0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20107_02 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD0LD_0RA1LE_0LC0RF_1LF0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20107_03 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_0RC0LE_0LF1RB_0LA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20107_04 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RG_0LA0LE_0LF---_1LG0RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LG_0RA0RE_0RF---_1RG0LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20107_05 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RG_0LA0LE_0LF---_1LG1LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LG_0RA0RE_0RF---_1RG1RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20107_06 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RG_0LA0LE_0LF---_1LG1LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LG_0RA0RE_0RF---_1RG1RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_20107_07 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE0LG_1RF1LF_0LD0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE0RG_1LF1RF_0RD0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20107_08 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LD_1RC1LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RD_1LC1RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20107_09 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RC1LE_0LF1LG_1LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LC1RE_0RF1RG_1RD0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20107_10 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LE_0LF0RA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RE_0RF0LA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20107_11 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LE_0LF0RA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RE_0RF0LA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20107_12 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0LD_---1LE_0LF1LB_1LC0RC_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20107_13 : ~halts (TM_from_str "1RB1RC_1LC---_0LD0RD_1RG1RE_1LF0LC_0RE1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20107_14 : ~halts (TM_from_str "1RB1RC_1LC---_0LF0RD_1RG0RE_1LC1RG_0LD0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
