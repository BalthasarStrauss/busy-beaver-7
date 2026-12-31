(* SBC7_14970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14970_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE1RG_1RA0LB_0RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14970_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE1RG_1RF0LB_0RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14970_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RD1LA_0RE1RA_0LA0RG_1LE0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LD1RA_0LE1LA_0RA0LG_1RE0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14970_03 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RD1LA_0RE1RA_0LA0RG_1LE0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LD1RA_0LE1LA_0RA0LG_1RE0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14970_04 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LB_1LC0RC_0RG1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RB_1RC0LC_0LG1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_05 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LB_1LC0RC_1RG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RB_1RC0LC_1LG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14970_06 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LB_1LC1RB_0RG1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RB_1RC1LB_0LG1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LB_1LC1RB_0RG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RB_1RC1LB_0LG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_08 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LB_1LC1RB_1RG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RB_1RC1LB_1LG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_09 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LF_1LC0RC_0RG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RF_1RC0LC_0LG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1LA_0RE1LF_1LC1RB_0RG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RA1RA_0LE1RF_1RC1LB_0LG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_11 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_12 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1RD_0RE0LG_1LC1RA_0LE---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14970_13 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1LD_0LE1RA_1LA1LB_1LD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14970_14 : ~halts (TM_from_str "1RB0RF_0LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
