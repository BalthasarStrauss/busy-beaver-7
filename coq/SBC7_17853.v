(* SBC7_17853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17853_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1RB0LA_0LF0RE_1LE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1LB0RA_0RF0LE_1RE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17853_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE0LD_0LC---_0LF0LA_0RA0RF_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RE0RD_0RC---_0RF0RA_0LA0LF_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17853_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE0LD_0LC---_0LF0LA_0RA0RF_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RE0RD_0RC---_0RF0RA_0LA0LF_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE0LD_1LA---_0LF1LG_0RA0RE_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LE0RD_1RA---_0RF1RG_0LA0LE_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_1LE1LA_1LF0LF_1RB0RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_1RE1RA_1RF0RF_1LB0LF_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17853_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_0RE1LF_1LA0RD_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_0LE1RF_1RA0LD_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17853_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RE1LA_0RA---_0LF1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LE1RA_0LA---_0RF1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17853_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RE1LA_0RA---_0RA1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LE1RA_0LA---_0LA1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE---_0RF1LC_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE---_0LF1RC_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE---_1RB1LC_0LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE---_1LB1RC_0RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE1LA_0RD1LC_0LF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE1RA_0LD1RC_0RF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17853_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_0LE0RC_1LC1LA_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE0RD_0RE0LC_1RC1RA_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17853_12 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LC_1RE0LA_1LF0RA_0LE0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RC_1LE0RA_1RF0LA_0RE0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0LD_1RE0LA_1LB1LD_1LA0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE0RD_1LE0RA_1RB1RD_1RA0LF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17853_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RA0LD_1LE1LA_0RD1LC_0LF0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LA0RD_1RE1RA_0LD1RC_0RF0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
