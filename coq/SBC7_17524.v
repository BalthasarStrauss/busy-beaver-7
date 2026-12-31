(* SBC7_17524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17524_00 : ~halts (TM_from_str "1RB0LC_0LA1LF_0RD---_1RE1LG_1LB0RA_1LD0RA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_0LD---_1LE1RG_1RB0LA_1RD0LA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17524_01 : ~halts (TM_from_str "1RB0LC_0LA1LF_0RD---_1RE1LG_1LB0RA_1LD0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_0LD---_1LE1RG_1RB0LA_1RD0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17524_02 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD0RG_1LE1RA_1LF0LE_1LC0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_1LD0LG_1RE1LA_1RF0RE_1RC0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17524_03 : ~halts (TM_from_str "1RB0LC_0LC---_0LA0LD_1LE1LF_0RF0RG_1LC1RG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_0RA0RD_1RE1RF_0LF0LG_1RC1LG_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17524_04 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LA1RB_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RA1LB_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_17524_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_1LE0LD_0LA0RF_1RE0LC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_1RE0RD_0RA0LF_1LE0RC_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17524_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_1LA0LF_0RC1RB_0LG1LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RA_1RA0RF_0LC1LB_0RG1RD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17524_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_0LF1LG_1LA---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_0RF1RG_1RA---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17524_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17524_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RF_1LE---_0LA0LB_1RB1RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LF_1RE---_0RA0RB_1LB1LG_1LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17524_10 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LD1RF_0RE1LG_0LA1RF_0RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RC_1RD1LF_0LE1RG_0RA1LF_0LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17524_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0RG1LE_1RF0RA_1RG0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0LG1RE_1LF0LA_1LG0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17524_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_1RG0RE_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_1LG0LE_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110010 d1=110110 d1a=- *)
Lemma sbc7_17524_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LG0RE_1RF0RG_1RC1RD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RG0LE_1LF0LG_1LC1LD_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17524_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1RF1LE_1RF0RA_0RG0RE_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1LF1RE_1LF0LA_0LG0LE_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.
