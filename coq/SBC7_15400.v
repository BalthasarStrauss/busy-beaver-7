(* SBC7_15400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_00 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LF_0LA0RB_0LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RF_0RA0LB_0RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_01 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LF0RD_1LE1RB_1RE0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RF0LD_1RE1LB_1LE0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15400_02 : ~halts (TM_from_str "1RB1LC_0LC0LF_1RD1LB_0RE0RG_1RA1RC_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15400_03 : ~halts (TM_from_str "1RB1LC_0LC0LG_1LE1RD_0RC0LF_0LA0LD_---0RA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RG_1RE1LD_0LC0RF_0RA0RD_---0LA_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15400_04 : ~halts (TM_from_str "1RB1LC_0LC0LG_1LE1RD_0RC0LF_0LA0LD_1LB0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RG_1RE1LD_0LC0RF_0RA0RD_1RB0LA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_05 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LE1RD_0RC0LB_0RF0LG_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0RE1LD_0LC0RB_0LF0RG_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15400_06 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LG0LD_0RE0LF_1LD1RE_1LG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0RG0RD_0LE0RF_1RD1LE_1RG---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_07 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LG1RD_1LE0LB_0LA1RF_---0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0RG1LD_1RE0RB_0RA1LF_---0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_08 : ~halts (TM_from_str "1RB1LC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_09 : ~halts (TM_from_str "1RB1LC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_10 : ~halts (TM_from_str "1RB1LC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_11 : ~halts (TM_from_str "1RB1LC_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_12 : ~halts (TM_from_str "1RB1LC_0LC0RA_1LE1RD_0RC0LB_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_1RE1LD_0LC0RB_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_13 : ~halts (TM_from_str "1RB1LC_0LC0RA_1LE1RD_0RC0LB_0LA0RF_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_1RE1LD_0LC0RB_0RA0LF_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15400_14 : ~halts (TM_from_str "1RB1LC_0LC0RA_1LE1RD_0RC0LB_0LA1RF_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_1RE1LD_0LC0RB_0RA1LF_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
