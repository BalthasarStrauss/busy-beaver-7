(* SBC7_16389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16389_00 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1LF_0LA0LD_1LG1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1RF_0RA0RD_1RG1RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16389_01 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1RA_1LA1RE_---0LG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1LA_1RA1LE_---0RG_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16389_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1RG_1LA1RE_---0LG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1LG_1RA1LE_---0RG_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16389_03 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1RA_0RE1LB_1LF---_0LA1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16389_04 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD1LD_0RE0RF_1LF1RA_0LA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16389_05 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD1RA_0RE0RF_1LF1LB_0LA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16389_06 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0LA_1RE---_1LA0RG_0LE0RF_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0LD0RA_1LE---_1RA0LG_0RE0LF_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16389_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LA_1LE0RE_0LA0LD_---1LG_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16389_08 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD0LE_1LC1RB_1LA---_1LG0LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16389_09 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD0RE_1RE1RB_0LE1LF_1LC0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16389_10 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16389_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16389_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA0RG_1LD0LB_0LG1LD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1RA0LG_1RD0RB_0RG1RD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16389_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA0RG_1LD0RD_0LG1LD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1RA0LG_1RD0LD_0RG1RD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16389_14 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0LB_1LA0RG_1LD---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0RB_1RA0LG_1RD---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
