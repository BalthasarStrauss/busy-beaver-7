(* SBC7_19359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19359_00 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1RF_1LB1RC_0LA---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_19359_01 : ~halts (TM_from_str "1RB1LB_0LC1LB_1LF1LD_1RC1RE_0RA0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RB_1RF1RD_1LC1LE_0LA0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_19359_02 : ~halts (TM_from_str "1RB1LB_0LC1LB_1LF1LD_1RC1RE_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RB_1RF1RD_1LC1LE_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19359_03 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LF0LD_0RE0LB_0RF---_1RG0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1RF0RD_0LE0RB_0LF---_1LG0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19359_04 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD0LD_0RE1RF_1LB1RC_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19359_05 : ~halts (TM_from_str "1RB1LB_0LC1LF_0LE0RD_1LE0RA_0RF0LC_0LG1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_0RE0LD_1RE0LA_0LF0RC_0RG1LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19359_06 : ~halts (TM_from_str "1RB1LB_0LC1LF_0LE0RD_1LE0RA_0RF0LF_0LG1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_0RE0LD_1RE0LA_0LF0RF_0RG1LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19359_07 : ~halts (TM_from_str "1RB1LB_0LC1LG_---1LD_1LE0LG_0RF1LA_1RD1RF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_---1RD_1RE0RG_0LF1RA_1LD1LF_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19359_08 : ~halts (TM_from_str "1RB1LB_0LC1LG_0RD1RC_1RE---_1LF1RC_0LA0LF_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0LD1LC_1LE---_1RF1LC_0RA0RF_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19359_09 : ~halts (TM_from_str "1RB1LB_0LC1LG_0RD1RC_1RE---_1LF1RC_0LA0LF_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0LD1LC_1LE---_1RF1LC_0RA0RF_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19359_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19359_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RC_1RE0RB_1LF1LD_---0LG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LD_1RA0LC_1LE0LB_1RF1RD_---0RG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19359_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19359_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19359_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1LB---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
