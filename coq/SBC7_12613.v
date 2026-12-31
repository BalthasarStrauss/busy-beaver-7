(* SBC7_12613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12613_00 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RA_1RF0LE_1LD1RC_0RG1RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_12613_01 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_1LF1LA_0RF0LD_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A F [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12613_02 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD1LA_1LE1RB_0LB0RC_0LG---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_12613_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LD1RC_1RD1RE_0LA0RG_1LB1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12613_04 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12613_05 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_0LG1LB_0RA---_0LC0RB_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_0RG1RB_0LA---_0RC0LB_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12613_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12613_07 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_0LE0LB_1RF1LC_0LA1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LF_0RE0RB_1LF1RC_0RA1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12613_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LC1RA_1RF1LE_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12613_09 : ~halts (TM_from_str "1RB0RF_0RC0RD_0LD1LC_0RE1LG_0LF0RA_1RC---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12613_10 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LA0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12613_11 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_12613_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1LC1LB_---0RA_0LG1RE_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LE1RA_1RC1RB_---0LA_0RG1LE_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12613_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RG0LD_1RE0LE_1RB0LA_---1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_12613_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LG0LD_1RA0LB_---1RF_1RG0RD_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
