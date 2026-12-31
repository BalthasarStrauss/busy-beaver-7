(* SBC7_17909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17909_00 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_0RB1LC_1LD1LF_0LG0RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_0LB1RC_1RD1RF_0RG0LC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17909_01 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_17909_02 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_1RE1LG_1RF0RF_0RA0LC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_1LE1RG_1LF0LF_0LA0RC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C E [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_03 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1RB_1RE1LF_0RB0LC_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RA_0RD1LB_1LE1RF_0LB0RC_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_04 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1RB_1RE1LF_0RB0LC_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RA_0RD1LB_1LE1RF_0LB0RC_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_05 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1RB_1RE1LF_0RB0LC_0LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RA_0RD1LB_1LE1RF_0LB0RC_0RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17909_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1RA_1LE0RA_1LB1LB_0LG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1LA_1RE0LA_1RB1RB_0RG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE0RF_0RF---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE0LF_0LF---_1LG1RF_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_08 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RG_0RF---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LG_0LF---_1LG1RF_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RG_1RF---_1LA1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LG_1LF---_1RA1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17909_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RG_1RF---_1LA1RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LG_1LF---_1RA1LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17909_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0LD_0RF---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0RD_0LF---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17909_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RF_0RD1LG_1RD1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LF_0LD1RG_1LD1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17909_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RF_1RC0LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LF_1LC0RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17909_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RF_1RC1LG_1RD1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LF_1LC1RG_1LD1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
