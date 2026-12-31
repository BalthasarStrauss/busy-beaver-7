(* SBC7_16507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16507_00 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16507_01 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LD_1LE0RF_0LF1RF_0LA0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RD_1RE0LF_0RF1LF_0RA0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16507_02 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD0RA_1LE---_0LG0RF_0LD0LC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD0LA_1RE---_0RG0LF_0RD0RC_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16507_03 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD0RF_1LE---_0LA0RB_1RB1LA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD0LF_1RE---_0RA0LB_1LB1RA_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16507_04 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD0RF_1LE---_0LA0RB_1RB1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD0LF_1RE---_0RA0LB_1LB1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16507_05 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RA_1LE1LF_---1RF_0RE0RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16507_06 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_0LE---_0RF1LF_0LA0RB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16507_07 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_0LE---_0RF1RF_0LA0RB_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16507_08 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_0LE0RB_0RF1RC_0LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16507_09 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_0LE1RA_0RG1RF_1LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16507_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16507_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16507_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0RA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0LA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16507_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_1LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_1RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16507_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_1LB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_1RB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
