(* SBC7_14904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_14904_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LE1LD_0LB0LE_0RF0RF_1LG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RE1RD_0RB0RE_0LF0LF_1RG1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14904_01 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LE1LD_1LB0LC_0RF0LG_1RC1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RE1RD_1RB0RC_0LF0RG_1LC1LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14904_02 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LF0LD_0RE---_0RF0LB_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RF0RD_0LE---_0LF0RB_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14904_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LA0LD_1LE0LF_1RA0RG_1LE---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RA0RD_1RE0RF_1LA0LG_1RE---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14904_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LA0LD_1LE1LF_1RA0RG_0RC---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RA0RD_1RE1RF_1LA0LG_0LC---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14904_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD0LB_1LE1RF_1RD1LB_0LA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD0RB_1RE1LF_1LD1RB_0RA1LF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=1 *)
Lemma sbc7_14904_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LB_1LE0LA_1RF1RF_0RA1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD1RB_1RE0RA_1LF1LF_0LA1LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_14904_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LB_1LE0LA_1RF1RF_0RA1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD1RB_1RE0RA_1LF1LF_0LA1LC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14904_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0LA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14904_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0RD_0LC0LD_1RF1LB_0RB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0LD_0RC0RD_1LF1RB_0LB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14904_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1RD_---1RE_1RF1LB_0RB0LA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1LD_---1LE_1LF1RB_0LB0RA_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14904_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF1LD_0RE0LC_1RA0LB_1LE0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF1RD_0LE0RC_1LA0RB_1RE0LE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14904_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LA1LD_0RA---_0RF0LF_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14904_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1LA0LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1RA0RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14904_14 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0RD_1LE0LD_1LF0RF_1LC0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0LD_1RE0RD_1RF0LF_1RC0LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
