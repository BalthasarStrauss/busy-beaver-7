(* SBC7_19635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19635_00 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RB_1LE1RB_0LF0LG_0LB0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LB_1RE1LB_0RF0RG_0RB0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19635_01 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE0LG_0LF0LE_1RC0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE0RG_0RF0RE_1LC0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19635_02 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LG_1RC0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RG_1LC0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19635_03 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_1LF0LG_1RC0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_1RF0RG_1LC0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19635_04 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RG_0LE0LF_1LA0LC_1LE---_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LG_0RE0RF_1RA0RC_1RE---_1LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19635_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD0LE_1LE0RF_0LF0LB_0LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_0LD0RE_1RE0LF_0RF0RB_0RA0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19635_06 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LE_0LC0LA_1LG1RF_1RC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RE_0RC0RA_1RG1LF_1LC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19635_07 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LE_0LG0LA_0RE1RF_1RC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RE_0RG0RA_0LE1LF_1LC0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19635_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LG_1RE0RB_0LF0RA_1LC0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RG_1LE0LB_0RF0LA_1RC0RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19635_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LD1RF_1RB0LA_---0LD_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19635_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0RB0LB_0LG---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0LB0RB_0RG---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F D [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19635_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA1LG_0LE0RA_1LC0LE_0LD1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA1RG_0RE0LA_1RC0RE_0RD1LF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19635_12 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA1LG_1RF0LE_1LC0LD_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA1RG_1LF0RE_1RC0RD_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19635_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA1LG_1RF0LE_1LC0LE_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA1RG_1LF0RE_1RC0RE_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19635_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA1RC_1LE0LE_1LF1LD_1LC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA1LC_1RE0RE_1RF1RD_1RC0LG_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
