(* SBC7_17703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17703_00 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1LA0RG_1LF0LA_1RD0RC_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1RA0LG_1RF0RA_1LD0LC_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17703_01 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LC_0RE1RD_0RG1RF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RC_0LE1LD_0LG1LF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17703_02 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LF1LD_1LE1RG_1LA1LB_0RD0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RF1RD_1RE1LG_1RA1RB_0LD0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17703_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17703_04 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LA0LD_0RE---_1LC0RG_1LD1RE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RA0RD_0LE---_1RC0LG_1RD1LE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17703_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE0RD_1LB1RB_1LE1LA_0RG1RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE0LD_1RB1LB_1RE1RA_0LG1LC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17703_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE1RD_1LE---_1LF0LD_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE1LD_1RE---_1RF0RD_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17703_07 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RC0LD_1LA1LF_1LG0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_0LC0RD_1RA1RF_1RG0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17703_08 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_0LE0LA_1LF0RC_1LA1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_0RE0RA_1RF0LC_1RA1LE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17703_09 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LG1LD_1LE---_1LA1LB_0RA1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RG1RD_1RE---_1RA1RB_0LA1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17703_10 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17703_11 : ~halts (TM_from_str "1RB0LB_0RC0RA_1LD1RF_1LE0LA_0LA0RA_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_1RD1LF_1RE0RA_0RA0LA_---1LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17703_12 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD1LF_1LE1RC_0RF---_0LG1RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RB_0LD1RF_1RE1LC_0LF---_0RG1LF_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17703_13 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD1LG_1LE1RC_1RF---_1LD1LA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RB_0LD1RG_1RE1LC_1LF---_1RD1RA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_17703_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0RG0RF_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0LG0LF_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
