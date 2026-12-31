(* SBC7_13973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13973_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_1LE0RD_0LB1RD_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_1RE0LD_0RB1LD_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13973_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RC_0LA1LB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LC_0RA1RB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13973_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RE_0LC0RB_0RF0LD_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13973_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RG_0LA---_1LB1RA_0LG0LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LG_0RA---_1RB1LA_0RG0RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13973_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RG_0LA1LF_1LD---_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LG_0RA1RF_1RD---_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13973_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RE_1RE0LA_0RF---_1LG1RB_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13973_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD0LA_1LE0LA_1LF0LF_1LA1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD0RA_1RE0RA_1RF0RF_1RA1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13973_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD0LA_1LE1LB_1LF0LF_1LA1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD0RA_1RE1RB_1RF0RF_1RA1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=01 *)
Lemma sbc7_13973_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD0RF_1RE0LA_1LF1LD_0LB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD0LF_1LE0RA_1RF1RD_0RB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13973_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD1LC_1LE0LA_1LF0LF_1LA1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD1RC_1RE0RA_1RF0RF_1RA1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13973_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LB1RD_1LD0RA_1LF---_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1RB1LD_1RD0LA_1RF---_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13973_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RD_1LA0RF_1LF0LB_0LA1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LD_1RA0LF_1RF0RB_0RA1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13973_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RD_1LA0RF_1LF1LB_0LA1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LD_1RA0LF_1RF1RB_0RA1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13973_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RE_0LA---_1RF0LG_1RA0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13973_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RF_0LA---_0LB1RD_1RA1RD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
