(* SBC7_14965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14965_00 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0RD_1RE---_1LE1LA_1LG0RC_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14965_01 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RD0LC_1LE1RG_1LC1RF_0LF0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14965_02 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RD0LD_0RE1LB_1LB1RC_0RE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_03 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RE1LD_1LB1LG_0RA0RA_0LC1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1LE1RD_1RB1RG_0LA0LA_0RC1RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_04 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RE1LD_1LB1LG_0RA0RA_0LC1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1LE1RD_1RB1RG_0LA0LA_0RC1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14965_05 : ~halts (TM_from_str "1RB0RF_0LC0LG_0LA1RD_0RE0LA_1LC1RA_0LE---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14965_06 : ~halts (TM_from_str "1RB0RF_0LC0LG_0LA1RD_0RE0LD_1LC1RA_0LE---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14965_07 : ~halts (TM_from_str "1RB0RF_0LC0LG_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_08 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LE0LD_0RB0RF_1RA1LB_1RD0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1RE0RD_0LB0LF_1LA1RB_1LD0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14965_09 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LF1RD_1RE0RB_0RC1LA_0LD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_14965_10 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE0LD_1LE1LA_0RF---_1LF1RG_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE0RD_1RE1RA_0LF---_1RF1LG_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G D [0] [0] [1;0;1] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_11 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB0RA_0RA---_0LC1LE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB0LA_0LA---_0RC1RE_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_12 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LF_0RA---_0LC1LE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RF_0LA---_0RC1RE_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_13 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LF_0RA---_0LC1LE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RF_0LA---_0RC1RE_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14965_14 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LG_0RA---_0LC1LE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RG_0LA---_0RC1RE_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
