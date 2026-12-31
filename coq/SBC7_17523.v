(* SBC7_17523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17523_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1RE0LE_1LD1LF_---1LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1LE0RE_1RD1RF_---1RC_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17523_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_1RE---_0RF1LF_0LC1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1RD_1LE---_0LF1RF_0RC1RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17523_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_1LB0LB_1LA1RG_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_1RB0RB_1RA1LG_0LC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17523_03 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD1RB_---0LE_1LA1LF_0LB0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD1LB_---0RE_1RA1RF_0RB0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17523_04 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_0RA0LE_0LD0LF_0LB0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_0LA0RE_0RD0RF_0RB0LE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17523_05 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_0RG0LE_0LD0LF_0RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_0LG0RE_0RD0RF_0LG---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17523_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0LC_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0RC_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17523_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LG_1LE0LB_1RF0LC_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RG_1RE0RB_1LF0RC_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17523_08 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RG_1LB1RF_1RD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LG_1RB1LF_1LD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17523_09 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD0RE_1RE1LB_1LA1RF_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD0LE_1LE1RB_1RA1LF_0LD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17523_10 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1LD_1RE1LB_1LA1RF_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD1RD_1LE1RB_1RA1LF_0LD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17523_11 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1LG_1RE0LE_1LF0RA_1LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1LD1RG_1LE0RE_1RF0LA_1RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17523_12 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0LG_1LA0LB_1LA0RF_1RE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0RG_1RA0RB_1RA0LF_1LE0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17523_13 : ~halts (TM_from_str "1RB0LC_0LA0RG_0LD0RB_0LE0RC_1LF1LB_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LG_0RD0LB_0RE0LC_1RF1RB_1LG---_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17523_14 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD0LF_0RE1LB_1LA1RF_0RD0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1RD0RF_0LE1RB_1RA1LF_0LD0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.
