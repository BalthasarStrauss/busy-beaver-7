(* SBC7_16468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16468_00 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1LE0RE_1LA0RG_0LG1LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB---_1RE0LE_1RA0LG_0RG1RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16468_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RB_1LF1RE_0LA1RG_0LE1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16468_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB1LA_1LE1RE_0LA0RG_0LE1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB1RA_1RE1LE_0RA0LG_0RE1LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16468_03 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB1LA_1LE1RE_0LA0RG_0LE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB1RA_1RE1LE_0RA0LG_0RE1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16468_04 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB1LE_---1LE_0LA0RE_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB1RE_---1RE_0RA0LE_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16468_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LC_0LF1LE_0LG0LC_1RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0RC_0RF1RE_0RG0RC_1LE---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16468_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_---0LE_0LA1RB_1LG0RE_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_---0RE_0RA1LB_1RG0LE_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16468_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LE_1LC1RB_---1LA_1LG0LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16468_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LC_1RE1LC_0RF---_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16468_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LA_1RE1LD_1LC1RB_---1LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16468_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RE_1LA0LC_1RD0RG_1LD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LE_1RA0RC_1LD0LG_1RD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16468_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RA_0LF0LE_0LG0LC_1RF0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_16468_12 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1LA1LD_0RE1RB_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1RA1RD_0LE1LB_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16468_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LE_0LA0RC_0LA0RB_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RE_0RA0LC_0RA0LB_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16468_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LE_0LA0RC_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RE_0RA0LC_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
