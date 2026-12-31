(* SBC7_14044.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14044) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_00 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RA0RD_0LA1LE_0LF---_0RG1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LA0LD_0RA1RE_0RF---_0LG1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_01 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RA0RD_0LA1LE_0LF---_1RA1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LA0LD_0RA1RE_0RF---_1LA1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_02 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RB0RD_0LA1LE_0LF---_1RC1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LB0LD_0RA1RE_0RF---_1LC1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14044_03 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RB1RD_---0RE_1LE1RF_0RA0LB_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LB1LD_---0LE_1RE1LF_0LA0RB_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_04 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_05 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD0LC_0RE1RA_0LG1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14044_06 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1RD_0LE0LA_1LB1LC_0RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LF1LD_0RE0RA_1RB1RC_0LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14044_07 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RG1LD_1LE0RA_0RE1LF_0LC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LG1RD_1RE0LA_0LE1RF_0RC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14044_08 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RG1LD_1LE0RA_0RE1LF_0LC---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LG1RD_1RE0LA_0LE1RF_0RC---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14044_09 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LE1RD_0RD0RB_1LD1LF_0LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RE1LD_0LD0LB_1RD1RF_0RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1] [0] [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14044_10 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LE1RD_0RE0RB_1LD1LF_0LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RE1LD_0LE0LB_1RD1RF_0RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1] [0] [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14044_11 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LF1LD_1RE1LG_0RC0LF_0LD0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RF1RD_1LE1RG_0LC0RF_0RD0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14044_12 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RE1LD_0LC0RE_1LF0RG_1LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LE1RD_0RC0LE_1RF0LG_1RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14044_13 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_0LG0RB_1LD1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_0RG0LB_1RD1RF_0RE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14044_14 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_1LG0RB_1LD1LF_0LE0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_1RG0LB_1RD1RF_0RE0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
