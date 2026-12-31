(* SBC7_17804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17804_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RE_0LE0LD_0LF0LG_1RA1LC_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LE_0RE0RD_0RF0RG_1LA1RC_0LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17804_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LG_0LE0RA_1LC1LF_1LC0LF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RG_0RE0LA_1RC1RF_1RC0RF_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17804_02 : ~halts (TM_from_str "1RB---_0LC0LB_0LD0RB_1LE1LF_0RF0RF_1LB1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0RD0LB_1RE1RF_0LF0LF_1RB1LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17804_03 : ~halts (TM_from_str "1RB---_0LC0LD_0RE1RD_0LE1RE_0RG1LF_0LB1LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LE1LD_0RE1LE_0LG1RF_0RB1RA_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17804_04 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LC_1RB0LB_0RF1RE_0RA1RG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RC_1LB0RB_0LF1LE_0LA1LG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17804_05 : ~halts (TM_from_str "1RB---_0LC0LE_1LE0RD_1LA1LD_0LG1RF_0RC0LB_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RE0LD_1RA1RD_0RG1LF_0LC0RB_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17804_06 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RE_0RD1RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LE_0LD1LG_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17804_07 : ~halts (TM_from_str "1RB---_0LC0LG_1RB0RD_1RE1LF_1LF0RC_1LB0LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LB0LD_1LE1RF_1RF0LC_1RB0RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17804_08 : ~halts (TM_from_str "1RB---_0LC0RB_1LB0RD_1RE0LA_1LF1RB_1LG0LF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1RB0LD_1LE0RA_1RF1LB_1RG0RF_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_17804_09 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_1LE0RB_1LF0LE_1RG0LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LF1RD_1RE0LB_1RF0RE_1LG0RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17804_10 : ~halts (TM_from_str "1RB---_0LC0RC_0LD0LB_1LE1LF_0RF0RB_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RD0RB_1RE1RF_0LF0LB_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17804_11 : ~halts (TM_from_str "1RB---_0LC0RD_0RD0LD_1RE0LF_1LD0RB_1LG1LE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0LD0RD_1LE0RF_1RD0LB_1RG1RE_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17804_12 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LG_1LC0RF_1LF1LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RC_1LE1RG_1RC0LF_1RF1RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17804_13 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RG_1RA1LE_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LG_1LA1RE_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17804_14 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE1LA_0RF0LD_0RG1LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE1RA_0LF0RD_0LG1RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.
