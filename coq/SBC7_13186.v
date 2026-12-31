(* SBC7_13186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_00 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE---_0RG0LF_0RC1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13186_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE1RF_0RG0RF_0LC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_02 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RB_0RF0RB_1RC0LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_03 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE1LG_1RF0RA_1LB0LE_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13186_04 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LA_1LC1RE_1LF0RC_1LB0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RA_1RC1LE_1RF0LC_1RB0RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1LC_0LG1RE_0RF0LB_1LD0RC_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RA1RC_0RG1LE_0LF0RB_1RD0LC_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RA_1RB1LF_0LB1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LA_1LB1RF_0RB1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RB_0RG1LF_0LB1LA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LB_0LG1RF_0RB1RA_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_0RA1LC_0RC0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_0LA1RC_0LC0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE---_0RG1LF_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE---_0LG1RF_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RG_0RG1LF_0LB1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LG_0LG1RF_0RB1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13186_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE1RG_0RF1LC_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE1LG_0LF1RC_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13186_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RE_1RB1LF_0LB1LA_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LE_1LB1RF_0RB1RA_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
