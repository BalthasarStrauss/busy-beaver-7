(* SBC7_14182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14182_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1LC_1LE0RC_---1LF_1LB1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD1RC_1RE0LC_---1RF_1RB1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14182_01 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LD0RE_1RE1LC_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14182_02 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD0LA_0RE0LB_1LA1LB_1LE1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD0RA_0LE0RB_1RA1RB_1RE1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101011 d1=111011 d1a=- *)
Lemma sbc7_14182_03 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD0LA_0RE1LE_1RF1RB_1LG0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [0;1;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14182_04 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD1LD_0RE1LG_1LF0LB_0LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD1RD_0LE1RG_1RF0RB_0RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14182_05 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD1RF_1RE0RG_1LA---_1RB1RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14182_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RE_1LE0LF_0RA0LB_0LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LE_1RE0RF_0LA0RB_0RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14182_07 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1LF0LB_1LB---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1RF0RB_1RB---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14182_08 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1LF0LB_1LB---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1RF0RB_1RB---_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14182_09 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RD_0LA0RE_0LA1LF_0LG---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LD_0RA0LE_0RA1RF_0RG---_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14182_10 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RD_0LA0RE_0LA1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LD_0RA0LE_0RA1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14182_11 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RD_0LG0RE_0LA1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LD_0RG0LE_0RA1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14182_12 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RD_0LG0RE_0LG1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LD_0RG0LE_0RG1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14182_13 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RF_---0LE_1RB1LC_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LF_---0RE_1LB1RC_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14182_14 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RF_---0LE_1RB1LC_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LF_---0RE_1LB1RC_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
