(* SBC7_17471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17471_00 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RF_1LE0LD_1LA0LG_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LF_1RE0RD_1RA0RG_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17471_01 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RE_0LE1LF_1LA1RF_0LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LE_0RE1RF_1RA1LF_0RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17471_02 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD0LA_0LE0RA_1LC1LF_---0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD0RA_0RE0LA_1RC1RF_---0RG_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17471_03 : ~halts (TM_from_str "1RB0LD_0LC0LA_0RF1LD_1LE1LB_1LC0LG_1RE1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_0LF1RD_1RE1RB_1RC0RG_1LE1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17471_04 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RD0RD_1RE---_1LF0RG_0RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LD0LD_1LE---_1RF0LG_0LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17471_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_1RE0LG_1LF0RA_1LA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_1LE0RG_1RF0LA_1RA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17471_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LD1LC_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RD1RC_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17471_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_1RF---_1LC1LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_1LF---_1RC1RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17471_08 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LG0RD_1RE1LB_1LB0RA_---1LB_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_0RG0LD_1LE1RB_1RB0LA_---1RB_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=100110 d1a=- *)
Lemma sbc7_17471_09 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LA1RD_1RE0RB_0RC0RD_1LD1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RA1LD_1LE0LB_0LC0LD_1RD1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17471_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_17471_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RA_1LF1LE_0LA1RD_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LG_1RE0LA_1RF1RE_0RA1LD_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17471_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_1LF0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_1RF0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17471_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LB_0LA1LE_0LG0RF_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RB_0RA1RE_0RG0LF_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17471_14 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0LG_1RE1LF_0LA0RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0RG_1LE1RF_0RA0LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
