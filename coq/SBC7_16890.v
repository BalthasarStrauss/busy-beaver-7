(* SBC7_16890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0LE_0RG1LC_0RA---_1RE1RC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0LG_0RE1RE_0LF0RG_1RG1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16890_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RE_1RG1LC_---1LB_0RA1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16890_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RE_1RG1LC_---1LB_0RA1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD---_1LE1RG_0LB0RG_0RD0LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD0LA_1LE1RB_0LB0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_06 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_0RE0LD_1LC1RF_0RC1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16890_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_0RG1RE_1LB---_1LB0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LE_0LC0LA_0LB0RF_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RE_0RC0RA_0RB0LF_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16890_11 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LA---_0LB1LE_0LD0LF_1RA1LD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_1RA---_0RB1RE_0RD0RF_1LA1RD_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16890_12 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LA1LD_1RF0LE_0LB0RD_1LB1RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_1RA1RD_1LF0RE_0RB0LD_1RB1LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16890_13 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1LE_0LC0LA_0LB0RF_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1RE_0RC0RA_0RB0LF_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_16890_14 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RB_0LB1RE_---0RF_1LD0RA_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
