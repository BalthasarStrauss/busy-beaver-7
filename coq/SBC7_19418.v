(* SBC7_19418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19418_00 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1LG_0LA0LE_0RD0RF_1LD1RB_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19418_01 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1LG_1LE0RF_1RA0LF_0LA0LE_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD1RG_1RE0LF_1LA0RF_0RA0RE_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19418_02 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1LG_1LE1RF_0LA0LE_0RC1RB_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD1RG_1RE1LF_0RA0RE_0LC1LB_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_03 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_04 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RF_1RE0LF_1LB1RB_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_0RD0LF_1LE0RF_1RB1LB_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_05 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RF_1RE0LG_1LB---_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_0RD0LF_1LE0RG_1RB---_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_06 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RF_1RE0LG_1LB0RC_1LD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_0RD0LF_1LE0RG_1RB0LC_1RD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19418_07 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RG_1RE0LA_0RF---_1LC1RA_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_08 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19418_09 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0LE_0LA1RE_0RF0LG_0RD1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0RE_0RA1LE_0LF0RG_0LD1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_10 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RD_0LA0LE_0RF0LG_1RE1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LD_0RA0RE_0LF0RG_1LE1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_11 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RE_0LA0LF_0LA0RD_1RF0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LE_0RA0RF_0RA0LD_1LF0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19418_12 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RE_0LA0LF_0LA0RE_1RF0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LE_0RA0RF_0RA0LE_1LF0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19418_13 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RE_0LA0LF_1LG0RF_0LA1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LE_0RA0RF_1RG0LF_0RA1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19418_14 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RE_0LA1LG_0LA0RF_0LA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LE_0RA1RG_0RA0LF_0RA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
