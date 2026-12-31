(* SBC7_17714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17714_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1RC_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1LC_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17714_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_1LE1LA_0LF1LA_1RE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_1RE1RA_0RF1RA_1LE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17714_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_1LE0LA_1LF0RG_0RE1RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_1RE0RA_1RF0LG_0LE1LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17714_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_0LA1RE_1LA1RB_1LD0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_0RA1LE_1RA1LB_1RD0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17714_04 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LC1RE_1LC1RC_0LC1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0LD1RF_1RC1LE_1RC1LC_0RC1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17714_05 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RG0RB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LG0LB_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17714_06 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0RD_0RB0RG_0LC1LF_0LD0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0LD_0LB0LG_0RC1RF_0RD0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17714_07 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0RD_0RB0RG_0LC1LF_0LD1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0LD_0LB0LG_0RC1RF_0RD1RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17714_08 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_0LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_0RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17714_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1LB1LE_---0LF_1LB0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LA_1RB1RE_---0RF_1RB0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17714_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1LB1LE_---0LF_1LB0LF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LA_1RB1RE_---0RF_1RB0RF_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17714_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1LB1LE_0RF0LE_0LD---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LA_1RB1RE_0LF0RE_0RD---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17714_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_0LF0RD_1LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_0RF0LD_1RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17714_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RC_1LG1LE_0RA0LF_0LC---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD0LC_1RG1RE_0LA0RF_0RC---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17714_14 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE1RA_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE1LA_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
