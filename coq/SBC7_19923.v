(* SBC7_19923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA1RG_0LB1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA1LG_0RB1RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA1RG_0LB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA1LG_0RB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RG_1LE1RC_0LA0RF_0LB1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LG_1RE1LC_0RA0LF_0RB1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RG_1LE1RC_0LA1RC_0LB1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LG_1RE1LC_0RA1LC_0RB1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19923_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RA_0LF0LB_1LD1RG_1RF0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0LG_1LE1RC_1RC0LA_1LC0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0RG_1RE1LC_1LC0RA_1RC0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19923_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RA_1LB1RG_---0LA_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LA_1RB1LG_---0RA_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19923_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RD_1LB1RG_---0LA_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LD_1RB1LG_---0RA_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=111 d1=101 d1a=001 *)
Lemma sbc7_19923_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1LE0RC_0RD0LB_---1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1RE0LC_0LD0RB_---1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [1;1;1] [1;0;1] [1;1;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RG_1LE0RB_1RD1RA_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19923_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC1RD_1RE---_1LF0RB_0LA0LB_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19923_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC1RD_1RE---_1LF0RB_0LA0LB_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19923_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_1LE0RD_0LA---_0LB1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_1RE0LD_0RA---_0RB1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_19923_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LF_1LE0RG_0LA---_1LA0RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [1] [0;1;1] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19923_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RE_1LE1RC_0LA---_0LB1LA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LE_1RE1LC_0RA---_0RB1RA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
