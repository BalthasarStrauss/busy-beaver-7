(* SBC7_17791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17791_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LE0LE_1LF1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RE0RE_1RF1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17791_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_1RC0LE_1LF1LC_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_1LC0RE_1RF1RC_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17791_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RG_1LF1LE_1LA0LD_1RF0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LG_1RF1RE_1RA0RD_1LF0LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17791_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LA_1LD1LA_1LC1LF_0LG0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD1RA_1RD1RA_1RC1RF_0RG0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17791_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0RA1LA_0LF0LC_1LA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_0LA1RA_0RF0RC_1RA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17791_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LF_1RB1LA_1LC0LA_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RF_1LB1RA_1RC0RA_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17791_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LF_1RB1LA_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RF_1LB1RA_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17791_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LC_0RG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RC_0LG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17791_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0LD_1LG1LD_1RB0RA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0RD_1RG1RD_1LB0LA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17791_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1LG_1LF1LA_0LC---_1RB0LC_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1RG_1RF1RA_0RC---_1LB0RC_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17791_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0LF_1LD1LD_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA0RF_1RD1RD_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17791_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RA_0RG0LA_1LA0LF_0LD0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LA_0LG0RA_1RA0RF_0RD0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17791_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RA_0LF0RE_1LA0LD_0RG0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0RD0LA_0RF0LE_1RA0RD_0LG0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17791_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1LB1LA_0RB---_1RC1LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LA_1RB1RA_0LB---_1LC1RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17791_14 : ~halts (TM_from_str "1RB0LF_0LC---_0LF1RD_0RE0LE_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RF1LD_0LE0RE_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
