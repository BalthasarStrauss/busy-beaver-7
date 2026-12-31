(* SBC7_17436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17436_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RB_0LE0LG_1LF1LC_0LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LB_0RE0RG_1RF1RC_0RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17436_01 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RB_1LE0LF_0RD0LA_0LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LB_1RE0RF_0LD0RA_0RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A F [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17436_02 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LG_1LA0LF_0LF0RA_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_0RD0RG_1RA0RF_0RF0LA_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17436_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE1RB_0LA0LE_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_1RE1LB_0RA0RE_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17436_04 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_17436_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_0RG1LE_1RF0RA_0RC0RD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_0LG1RE_1LF0LA_0LC0LD_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17436_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_1LE1LE_1RC0RA_0RG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_1RE1RE_1LC0LA_0LG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17436_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1LE_0LA1RE_0RF1LF_1RD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1RE_0RA1LE_0LF1RF_1LD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17436_08 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0RF_0LB0LG_---1RA_1LG1RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD0LF_0RB0RG_---1LA_1RG1LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17436_09 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD0LF_0RE1RD_1LB0LE_1LD0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1LD0RF_0LE1LD_1RB0RE_1RD0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17436_10 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD---_1LE1RD_1LG0LF_0RC0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD---_1RE1LD_1RG0RF_0LC0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17436_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0LG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0RG0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17436_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17436_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_0LC0LE_0LG1LD_0RG---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_0RC0RE_0RG1RD_0LG---_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17436_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LC_0LF0LE_0LC1LD_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RC_0RF0RE_0RC1RD_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
