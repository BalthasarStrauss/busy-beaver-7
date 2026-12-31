(* SBC7_19478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19478_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0LE_0RC0LF_---0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0RE_0LC0RF_---0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19478_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0LE_0RC0LF_0LB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0RE_0LC0RF_0RB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19478_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0RB_0RC0LF_---0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0LB_0LC0RF_---0LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19478_03 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0RB_0RC0LF_---0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0LB_0LC0RF_---0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19478_04 : ~halts (TM_from_str "1RB1LC_0RC1LG_1RD0LG_1LE1RB_---0LF_0LA0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1LD0RG_1RE1LB_---0RF_0RA0RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19478_05 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1LF_0RF0LD_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1RF_0LF0RD_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19478_06 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1LF_0RF0LG_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1RF_0LF0RG_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19478_07 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1RB_0RF0LG_0RD---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1LB_0LF0RG_0LD---_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19478_08 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1RB_0RF0LG_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1LB_0LF0RG_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19478_09 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1RB_0RF0LG_0RD1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1LB_0LF0RG_0LD1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19478_10 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1RB_0RF1LG_0RD0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1LB_0LF1RG_0LD0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19478_11 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RE_0LA0LF_0LA0RF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LE_0RA0RF_0RA0LF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19478_12 : ~halts (TM_from_str "1RB1LC_0RC1RB_0RD0LE_1LE1LA_0LF0RA_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0LD0RE_1RE1RA_0RF0LA_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19478_13 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RD_0LA0RE_0LF1LE_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LD_0RA0LE_0RF1RE_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19478_14 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RD_0LA1RE_0LB0LF_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LD_0RA1LE_0RB0RF_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
