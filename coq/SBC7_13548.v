(* SBC7_13548.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13548) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13548_00 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_1LE0LF_1RC1LG_0RA0LA_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_1RE0RF_1LC1RG_0LA0RA_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13548_01 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD0RA_0RE1LE_1RF---_1LD0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD0LA_0LE1RE_1LF---_1RD0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13548_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LE1RD_0LA0RB_0LF0LF_1RA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RE1LD_0RA0LB_0RF0RF_1LA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13548_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LF1RD_---0LE_0LA0RB_1RG1LE_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RF1LD_---0RE_0RA0LB_1LG1RE_0LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RC1LD_0LE0RC_1LF0LA_0RG---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0LC1RD_0RE0LC_1RF0RA_0LG---_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13548_05 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0RA_1RE0LF_1RC0RE_1RB0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_06 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_0LA1RE_1LA1RB_1LD0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_0RA1LE_1RA1LB_1RD0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_0LA1RE_1LA1RB_1LD0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_0RA1LE_1RA1LB_1RD0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_08 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RE1RD_1LD0RE_0RB0LF_0LC1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13548_09 : ~halts (TM_from_str "1RB0LC_1RC---_0LD---_1RG1LE_1LF0RF_0LD1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13548_10 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RG_1LE0LD_0RF0LA_1LC1LB_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RD0LG_1RE0RD_0LF0RA_1RC1RB_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_11 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LE_1LE0RG_0LF1RA_0RG1LD_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RE_1RE0LG_0RF1LA_0LG1RD_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13548_12 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LE_1LE1LF_0LF1RA_0RG1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RE_1RE1RF_0RF1LA_0LG1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13548_13 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0RG_1LE1RA_0LF0RG_0LA0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13548_14 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0RG_1RE0LF_0LD0LG_1LD1RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
