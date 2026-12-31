(* SBC7_17373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17373_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RG_1LA---_1RC0LF_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LG_1RA---_1LC0RF_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_17373_01 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1LE0LF_1RC0RF_0RE0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LA0RD_1RE0RF_1LC0LF_0LE0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [0;0;1] [0] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17373_02 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LE1RD_0RE0RB_1LF0RC_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LA_1RE1LD_0LE0LB_1RF0LC_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17373_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RD_1LB1LF_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LD_1RB1RF_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17373_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RF_1LB1LF_0LA1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LF_1RB1RF_0RA1LB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17373_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LA_1LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RA_1RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17373_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LF_1RB1LA_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RF_1LB1RA_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17373_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1LG_1LA0RD_1LD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1RG_1RA0LD_1RD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17373_08 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LF_1LA0LB_0LE0RA_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_0RD0RF_1RA0RB_0RE0LA_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17373_09 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LG_1LA0LB_0LF0RA_1RB0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_0RD0RG_1RA0RB_0RF0LA_1LB0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17373_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LG_1LA0LF_0LE0RA_0RC1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_0RD0RG_1RA0RF_0RE0LA_0LC1LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17373_11 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD1LE_1RB1RD_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD1RE_1LB1LD_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17373_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG0LF_---0LC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG0RF_---0RC_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17373_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LE0LD_1LA1LF_0LG1RF_0RB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RE0RD_1RA1RF_0RG1LF_0LB---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17373_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE1LG_1LA0LG_1RC1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE1RG_1RA0RG_1LC1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
