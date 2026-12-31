(* SBC7_17962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17962_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1RD_1LE1RF_1LA0LE_0LG0RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_---1LD_1RE1LF_1RA0RE_0RG0LF_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17962_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1RD_1LE1RG_1LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_---1LD_1RE1LG_1RA0RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17962_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LA1LA_1LE0RF_1LA0LF_0RC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RA1RA_1RE0LF_1RA0RF_0LC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17962_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LE1LA_1LE0RF_1LA0LF_0RC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RE1RA_1RE0LF_1RA0RF_0LC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17962_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LE1RD_1LE1RF_1LA0RF_0LG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RE1LD_1RE1LF_1RA0LF_0RG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17962_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LE1RD_1LE1RG_1LA0RF_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RE1LD_1RE1LG_1RA0LF_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17962_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1LC1RE_0LE0RF_1RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1RC1LE_0RE0LF_1LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_17962_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LD1LB_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RD1RB_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17962_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD0RB_1LE1RG_1LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LD0LB_1RE1LG_1RA0RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17962_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB1LB_1RF1RG_0RA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB1RB_1LF1LG_0LA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17962_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB1LB_1RF1RG_0RA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB1RB_1LF1LG_0LA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_17962_11 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD1RC_1LE---_0LB1LA_1RE0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1LD1LC_1RE---_0RB1RA_1LE0LG_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17962_12 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RF1LD_1LE0RG_0LC0LF_0RD---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1LF1RD_1RE0LG_0RC0RF_0LD---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17962_13 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RE1LD_1LB0RF_0RD1LA_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1LE1RD_1RB0LF_0LD1RA_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17962_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD1RD_0LE---_1RG1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0LD1LD_0RE---_1LG1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
