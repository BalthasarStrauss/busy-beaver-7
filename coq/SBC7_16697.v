(* SBC7_16697.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16697) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16697_00 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_1RG1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16697_01 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_1RG1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16697_02 : ~halts (TM_from_str "1RB1RC_0LC1LE_1RE1LD_0LB1RB_0RF1RG_0RA0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16697_03 : ~halts (TM_from_str "1RB1RC_0LC1LG_0LB1RD_0RE0LF_1LF1RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RG_0RB1LD_0LE0RF_1RF1LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16697_04 : ~halts (TM_from_str "1RB1RC_0LC1LG_1LD1RD_0LE0LG_1RF1LC_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RG_1RD1LD_0RE0RG_1LF1RC_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16697_05 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0LD_0RB0RF_0LF1LE_1RD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0RD_0LB0LF_0RF1RE_1LD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16697_06 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0LD_0RB0RF_0LF1LE_1RG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0RD_0LB0LF_0RF1RE_1LG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16697_07 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0LD_0RB0RG_0LF1LE_1RD0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0RD_0LB0LG_0RF1RE_1LD0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16697_08 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0LD_0RB0RG_0LF1LE_1RD1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0RD_0LB0LG_0RF1RE_1LD1LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16697_09 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0LD_1LE0RF_0LF1LE_1RG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0RD_1RE0LF_0RF1RE_1LG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16697_10 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RE0LD_0RB0RG_0LF---_0LG1LF_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1LE0RD_0LB0LG_0RF---_0RG1RF_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16697_11 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RG1RD_0LE1LD_1RF0LF_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1LG1LD_0RE1RD_1LF0RF_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16697_12 : ~halts (TM_from_str "1RB1RC_0LC1RB_0RA1LD_1LE0LF_0LF0LB_1RC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LB_0LA1RD_1RE0RF_0RF0RB_1LC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16697_13 : ~halts (TM_from_str "1RB1RC_0LC1RB_0RA1LD_1LE0LF_0RA0LB_1RC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LB_0LA1RD_1RE0RF_0LA0RB_1LC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16697_14 : ~halts (TM_from_str "1RB1RC_0LC1RB_0RA1LD_1LE0LF_0RA0LB_1RE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LB_0LA1RD_1RE0RF_0LA0RB_1LE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
