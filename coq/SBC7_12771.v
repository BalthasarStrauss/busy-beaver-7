(* SBC7_12771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12771_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LE0RA_1LG0LF_1LB1LC_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RE0LA_1RG0RF_1RB1RC_1LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12771_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RB_1LE1RG_0RG1LF_0LB0LA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LB_1RE1LG_0LG1RF_0RB0RA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12771_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1LB0LG_1LF0LA_0LG0LE_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12771_03 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LA_1LE1LB_1LF1LC_1LB1LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RA_1RE1RB_1RF1RC_1RB1RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12771_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LF0RA_1RB1RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RF0LA_1LB1LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RA_1LA1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0LA_1RA1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0LD_1RB1LF_1LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0RD_1LB1RF_1RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1LC_1RB1LF_0LG0RE_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1RC_1LB1RF_0RG0LE_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LE_0LE0LD_1RB1LF_1LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RE_0RE0RD_1LB1RF_1RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0LF_1LF1LA_0LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0RF_1RF1RA_0RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_10 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RB_1RE1LF_0RF0LC_1LC1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD0LB_1LE1RF_0LF0RC_1RC1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_11 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RE_1RE0LB_1RF0RA_1LD0LE_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LB_1RB1LF_0LB1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LB_1RB1LF_0LB1LA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB1RA_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12771_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LE_1RB1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RE_1LB1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
