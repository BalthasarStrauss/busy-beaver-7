(* SBC7_20036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20036_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1LF_0LE0RE_1RF1LC_0RA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1RF_0RE0LE_1LF1RC_0LA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20036_03 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD0LA_1LB0RE_1RC1LF_0RF0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_20036_04 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD0RA_1LE1LG_0LF1LD_0LA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1LD0LA_1RE1RG_0RF1RD_0RA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_05 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE0LG_1RF1LC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE0RG_1LF1RC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE1LF_1RB1LC_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE1RF_1LB1RC_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20036_07 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RE_1LE0RB_1RD1RA_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20036_08 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RC_1LE0RB_1RD1RA_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B C D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20036_09 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RG_0LE0LB_1RA0LC_---0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20036_10 : ~halts (TM_from_str "1RB1RB_0RC0LG_0LD0RA_1LE---_0LF0LB_1LA0LC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_0RD0LA_1RE---_0RF0RB_1RA0RC_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_11 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1LF_1RB1LC_0RA---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1RF_1LB1RC_0LA---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_12 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20036_13 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD1LE_0RE1LA_1LF0RF_0LC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1LD1RE_0LE1RA_1RF0LF_0RC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20036_14 : ~halts (TM_from_str "1RB1RB_0RC0RA_0RD---_1RE0RF_1RF1RB_0LF1LG_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
