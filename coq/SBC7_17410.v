(* SBC7_17410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17410_00 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17410_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1LD_0RE1LF_1RC1RA_1LG---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1RD_0LE1RF_1LC1LA_1RG---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17410_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LA1RG_1LF0RD_0LD1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1RD_1RA1LG_1RF0LD_0RD1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17410_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA0RD_1LA0LC_1RD0RA_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA0LD_1RA0RC_1LD0LA_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17410_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LG1LD_1LA0RC_1LF0RD_0LD1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RG1RD_1RA0LC_1RF0LD_0RD1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17410_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1LD_1LE---_1LF1LB_0LC0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1RA1RD_1RE---_1RF1RB_0RC0RC_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17410_06 : ~halts (TM_from_str "1RB0LF_0LC1LF_1LG1RD_1LE---_1RA0RB_0LE0RF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_1RG1LD_1RE---_1LA0LB_0RE0LF_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17410_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RA_1LE1RD_0LA1LF_1LG1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LA_1RE1LD_0RA1RF_1RG1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17410_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0LA_0RE---_1LF1LB_0LG0RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0RA_0LE---_1RF1RB_0RG0LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17410_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LD_0RE---_1LF0LA_0LG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RD_0LE---_1RF0RA_0RG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17410_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RG_1LE---_0LF1LD_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LG_1RE---_0RF1RD_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17410_11 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA1LB_0RA0LE_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA1RB_0LA0RE_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17410_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RB_---1LA_0LG0LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LB_---1RA_0RG0RD_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17410_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1RB_---1LA_1LG0LD_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17410_14 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0LA_1LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0RA_1RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
