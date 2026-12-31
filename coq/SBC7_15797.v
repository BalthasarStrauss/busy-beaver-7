(* SBC7_15797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15797_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0LE_0LC0LA_1LG1RB_0RE1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0RE_0RC0RA_1RG1LB_0LE1LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15797_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RG_1RF0LE_1RA0LA_1LE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15797_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1RE0LA_0RB0LF_---0LG_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15797_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0LG_1LE0LB_1RG0LA_---1RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0RG_1RE0RB_1LG0RA_---1LG_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15797_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_0LG0RC_0RF---_1LC0RC_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_15797_05 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LF0RC_0RD---_0RG0LE_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_15797_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LF0RC_0RD---_0RG0RA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15797_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LF0RC_0RD---_0RG0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_15797_08 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LF0RC_0RD---_0RG1LF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LD_0LB0RE_1LF0RF_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RD_0RB0LE_1RF0LF_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LD_0LB0RE_1LF0RF_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RD_0RB0LE_1RF0LF_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LE_0LB0RE_1LF0RF_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RE_0RB0LE_1RF0LF_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_12 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LF_0LB0RE_1LF0RB_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RF_0RB0LE_1RF0LB_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_13 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LF_0LB0RE_1LF1LB_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RF_0RB0LE_1RF1RB_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15797_14 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD1LF_0LB0RE_1LF1LE_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD1RF_0RB0LE_1RF1RE_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
