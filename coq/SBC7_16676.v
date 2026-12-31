(* SBC7_16676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16676_00 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RC1LA_---1RF_0RG0LF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16676_01 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RD1LA_---1RF_0RG0LF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_02 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RE0LD_0RF1RA_0LC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16676_03 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RF1LA_0RF0LE_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_04 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0LF_0RE---_1LA1RF_0RG1LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16676_05 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0LF_1LE0RA_1RD1LG_---0RD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0RF_1RE0LA_1LD1RG_---0LD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16676_06 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RG_1LE---_1RF0LC_0LG0RC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LG_1RE---_1LF0RC_0RG0LC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16676_07 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1LF_1LE0RA_1RC1LG_---1RD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1RF_1RE0LA_1LC1RG_---1LD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16676_08 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD---_1LE1RG_0LF0RE_0RA0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_09 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RE_1LE1RA_0LF0RG_0RB0LC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_10 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RE_1LE1RA_0LF0RG_1RB0LC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16676_11 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD0RE_0LE0RA_1LA---_1RA0LG_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_12 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD1RF_1LE1RA_0RB0LC_0LE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16676_13 : ~halts (TM_from_str "1RB1RC_0LA1LF_1LD0RD_0LB0RE_0RC1RE_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1RD0LD_0RB0LE_0LC1LE_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16676_14 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD---_1LE0RA_1RF0LE_0RD0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1LD---_1RE0LA_1LF0RE_0LD0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
