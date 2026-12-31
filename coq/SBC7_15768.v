(* SBC7_15768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_00 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LA1RD_0LE0RB_0RB0LG_0RA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0RA1LD_0RE0LB_0LB0RG_0LA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15768_01 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LD0LB_0RE1RG_0RA1RA_1RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15768_02 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_03 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RF_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LF_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_04 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_05 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RG_0LA---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LG_0RA---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_06 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RG_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LG_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_07 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF0RG_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF0LG_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15768_08 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LF1RA_0RE0RD_1RC---_1RC0LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RF1LA_0LE0LD_1LC---_1LC0RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15768_09 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LF1RA_0RE0RD_1RC---_1RC0LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RF1LA_0LE0LD_1LC---_1LC0RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15768_10 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RE0RA_0LE0RC_1RA0RG_0LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15768_11 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RD_1LF0RE_1LF1LA_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LD_1RF0LE_1RF1RA_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15768_12 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15768_13 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LE0RD_---0RB_0LF0LC_1RA1LB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RE0LD_---0LB_0RF0RC_1LA1RB_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15768_14 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LE0RD_---0RB_0LF0LC_1RA1LB_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RE0LD_---0LB_0RF0RC_1LA1RB_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
