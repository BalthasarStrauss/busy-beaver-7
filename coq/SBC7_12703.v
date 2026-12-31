(* SBC7_12703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12703_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LA1RD_1RE0RG_0LF1LC_1LB1LF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RA1LD_1LE0LG_0RF1RC_1RB1RF_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12703_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_1RF0LE_1RC1LB_1LD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_1LF0RE_1LC1RB_1RD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12703_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LC1LD_1LE1LA_1RF0RC_1RC1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12703_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1RF_0LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12703_04 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12703_05 : ~halts (TM_from_str "1RB---_0LC0LF_0LD0RD_1RE1LA_1RF0RG_1LG0LF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RD0LD_1LE1RA_1LF0LG_1RG0RF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12703_06 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB1LA_0RD1LG_0RG0RC_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB1RA_0LD1RG_0LG0LC_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12703_07 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_0RE1RD_1LF0RF_1RC0LC_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_0LE1LD_1RF0LF_1LC0RC_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12703_08 : ~halts (TM_from_str "1RB---_0LC0LG_0LF0RD_0RE0RB_1LC1RA_1LD0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF0LD_0LE0LB_1RC1LA_1RD0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [1;0;0] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12703_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_1LC1RD_1RA1RF_1RG1RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12703_10 : ~halts (TM_from_str "1RB---_0LC0RA_0RF0RD_0LE1RB_1RC0LG_1LD1RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12703_11 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LG1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RG1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12703_12 : ~halts (TM_from_str "1RB---_0LC0RC_1LF1RD_0RE0LG_1LA0RG_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12703_13 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE0LG_0RF0LB_1LB1LC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE0RG_0LF0RB_1RB1RC_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12703_14 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_1RB0LG_1LF0LG_0RC0LA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_1LB0RG_1RF0RG_0LC0RA_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
