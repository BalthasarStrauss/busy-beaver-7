(* SBC7_13064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE0LG_0RF0LB_1LB1LC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE0RG_0LF0RB_1RB1RC_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13064_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LD1LC_1LE1RG_1LF0LE_1RB0RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RD1RC_1RE1LG_1RF0RE_1LB0LC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13064_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LF0RD_1RE1LB_1LB1RG_1LD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF0LD_1LE1RB_1RB1LG_1RD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_13064_03 : ~halts (TM_from_str "1RB---_0LC0RD_0RF1RD_1LE0LD_0LF1LC_1RA1RG_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13064_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE0LE_1RG1LF_1RG0LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE0RE_1LG1RF_1LG0RA_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_05 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0RE0LF_1LB1RB_0LG0RD_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RA_0LE0RF_1RB1LB_0RG0LD_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_06 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0RE0LF_1LB1RB_0LG0RF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RA_0LE0RF_1RB1LB_0RG0LF_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13064_07 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0RE1RF_1LB0RG_0RE1LF_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_09 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LG1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13064_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LF_1LB1RG_0RE1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13064_13 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1RD_1LB1RF_1RB0RD_1RA0LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13064_14 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LB_1RE0RF_0LD1RF_0RG0LA_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
