(* SBC7_13434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13434_00 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE1LG_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE1RG_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13434_01 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RG_0LE0LF_1RF1LC_0RC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LG_0RE0RF_1LF1RC_0LC---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13434_02 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RG_0LE0LF_1RF1LC_0RC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LG_0RE0RF_1LF1RC_0LC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13434_03 : ~halts (TM_from_str "1RB0LC_0RC1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13434_04 : ~halts (TM_from_str "1RB0LC_0RC1LB_0LD0RA_1LE---_1RF0RE_0LF1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RB_0RD0LA_1RE---_1LF0LE_0RF1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13434_05 : ~halts (TM_from_str "1RB0LC_0RC1LC_0LD0RA_1LE---_1RF0RE_0LF1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_0RD0LA_1RE---_1LF0LE_0RF1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13434_06 : ~halts (TM_from_str "1RB0LC_0RC1LC_0RD0RE_1LE1RG_0LF0RF_0LA0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13434_07 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD---_0LE0RB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13434_08 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD0RF_1LE0LG_0LA0RB_0LC1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD0LF_1RE0RG_0RA0LB_0RC1LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13434_09 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD0RF_1LE0LG_0LA1LD_0LC1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD0LF_1RE0RG_0RA1RD_0RC1LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13434_10 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD0RF_1LE1LG_0LA0RB_0LC1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD0LF_1RE1RG_0RA0LB_0RC1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13434_11 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD0RF_1LE1LG_0LA1LD_0LC1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD0LF_1RE1RG_0RA1RD_0RC1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13434_12 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1RE_0RC0RC_1LF0RB_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1LE_0LC0LC_1RF0LB_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13434_13 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD1RG_0LE0LA_1LF0RD_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_0LD1LG_0RE0RA_1RF0LD_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13434_14 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1RE_---0LE_0RG1LF_0LE0RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
