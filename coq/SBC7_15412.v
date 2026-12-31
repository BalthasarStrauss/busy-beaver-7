(* SBC7_15412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_00 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_01 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LG_0RE1LF_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RG_0LE1RF_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_02 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LG_0RE1LF_0LA---_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RG_0LE1RF_0RA---_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15412_03 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF0RD_1RE0LC_1LF0RG_1LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF0LD_1LE0RC_1RF0LG_1RD0LA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15412_04 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF0RD_1RE0LC_1LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF0LD_1LE0RC_1RF0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15412_05 : ~halts (TM_from_str "1RB1LC_0LC1LE_0RG0LD_1LA---_0LF1RF_1LC0RB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_0LG0RD_1RA---_0RF1LF_1RC0LB_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_06 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LG0RD_0LE1RB_1RF0LC_0RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RG0LD_0RE1LB_1LF0RC_0LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15412_07 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0LF_1LC1RA_---0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15412_08 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RB_1LC1RA_---0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15412_09 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RB_1LC1RA_0LG0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_10 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LB_0LA0RA_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RB_0RA0LA_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_11 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LB_0LA0RA_0RE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RB_0RA0LA_0LE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_12 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LB_0LA0RA_0RE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RB_0RA0LA_0LE0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_13 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LF_0LA0LD_---0RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RF_0RA0RD_---0LG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15412_14 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LG_0RB0LD_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RG_0LB0RD_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
