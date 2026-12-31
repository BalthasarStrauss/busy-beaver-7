(* SBC7_16583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16583_00 : ~halts (TM_from_str "1RB1RA_0LC1LE_0LD0RC_0RE0LG_1RF0LC_1LD0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RE_0RD0LC_0LE0RG_1LF0RC_1RD0RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16583_01 : ~halts (TM_from_str "1RB1RA_0LC1LE_1RD1LB_0RA---_0RF0RE_1RC1RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16583_02 : ~halts (TM_from_str "1RB1RA_0LC1LF_1LA0LD_1RE1LC_1RC---_0RG1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_03 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RE0LD_1LB0RC_0RA0LB_0RE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LE0RD_1RB0LC_0LA0RB_0LE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_04 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RE0LD_1LB0RC_0RA0LG_0RE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LE0RD_1RB0LC_0LA0RG_0LE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16583_05 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RE1LD_1RD0LE_0RA1LB_0LC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LE1RD_1LD0RE_0LA1RB_0RC0LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_06 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0LC0LB_0RA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0RC0RB_0LA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_07 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0LC0LB_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0RC0RB_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_08 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0LC0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0RC0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_09 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0LC0LG_0RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0RC0RG_0LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_10 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0RF0LB_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0LF0RB_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_11 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_12 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RG0LD_1LE0RC_0RF0LB_---1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LG0RD_1RE0LC_0LF0RB_---1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16583_13 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RG0LD_1LE0RF_0RF0LB_1RG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LG0RD_1RE0LF_0LF0RB_1LG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16583_14 : ~halts (TM_from_str "1RB1RA_0LC1LG_0RF1RD_0RE---_1LF1RC_0LA0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
