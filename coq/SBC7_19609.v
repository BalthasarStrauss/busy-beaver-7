(* SBC7_19609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19609_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_1LG0LE_0RG0LF_0RD1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19609_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RB1LC_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19609_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RB1LF_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19609_03 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RF1LC_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19609_04 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LE_0LC1LB_0LA1RF_0RG1RE_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RE_0RC1RB_0RA1LF_0LG1LE_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19609_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA---_1RF0LE_0RF1RG_1LG1RF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19609_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE0RF_0LB1RG_0LA0RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE0LF_0RB1LG_0RA0LF_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19609_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE1RF_0LB0LF_0RE0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE1LF_0RB0RF_0LE0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB0LC_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB0RC_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB0LC_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB0RC_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB0LG_0LA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB0RG_0RA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_19609_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB0LG_0LA1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB0RG_0RA1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB1LG_0LA0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB1RG_0RA0LF_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE0RF_0LB1LG_0LA1LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE0LF_0RB1RG_0RA1RC_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19609_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LC_1LE1LF_0LB0LC_0RG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RC_1RE1RF_0RB0RC_0LG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
