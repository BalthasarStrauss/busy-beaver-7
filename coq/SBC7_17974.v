(* SBC7_17974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17974_00 : ~halts (TM_from_str "1RB0LD_1LC1RC_---1LA_1RE1RD_0LG1LF_1RA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_---1RA_1LE1LD_0RG1RF_1LA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17974_01 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RF1LD_0LE1LG_1LA0RC_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_0LF1RD_0RE1RG_1RA0LC_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17974_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LE0LD_1LE---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RE0RD_1RE---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17974_03 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_1LE0LD_1RC0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LF_1RE0RD_1LC0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17974_04 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LE_1LE1LB_0LA0RF_0RG1LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RE_1RE1RB_0RA0LF_0LG1RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17974_05 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LE_1LE1LB_0LA0RF_0RG1LD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RE_1RE1RB_0RA0LF_0LG1RD_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17974_06 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LF_1LE1LB_0LA1LE_0RG0RF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RF_1RE1RB_0RA1RE_0LG0LF_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17974_07 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LF_1LE1LB_0LA1LE_0RG0RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RF_1RE1RB_0RA1RE_0LG0LF_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17974_08 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LG_1LE0RG_1RC0LF_0LD1RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17974_09 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RE_1LB0LD_1LD1RF_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LE_1RB0RD_1RD1LF_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17974_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA0LF_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17974_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_1LB0LE_1LB---_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LF_1RB0RE_1RB---_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17974_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_1LB1LE_0RA---_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LF_1RB1RE_0LA---_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_17974_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RD_1LE0RB_1LF0LA_0LC0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17974_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LF_1LE1LE_1LF0LG_0LC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RF_1RE1RE_1RF0RG_0RC0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
