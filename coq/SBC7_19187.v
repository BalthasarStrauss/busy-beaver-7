(* SBC7_19187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19187_00 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19187_01 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LG1LD_0LE0LB_1LF0LC_1LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1RG1RD_0RE0RB_1RF0RC_1RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19187_02 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD0LC_1LE0RA_---0LF_1RG0LC_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19187_03 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD1LB_0RE1LA_1LB1RC_---0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19187_04 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD1LB_0RE1LG_1LB1RC_---0LC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19187_05 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0RC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0LC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19187_06 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RE1LD_1LE1LF_1LC0LB_0RA1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LE1RD_1RE1RF_1RC0RB_0LA1RA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19187_07 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RF1LD_0LE0LB_1LF0LC_1LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LF1RD_0RE0RB_1RF0RC_1RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19187_08 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RF1LD_1LE0LB_1LF0RD_1LC0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LF1RD_1RE0RB_1RF0LD_1RC0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19187_09 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LE0RD_0RB1RE_0LF---_1RD0LA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19187_10 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RD0LD_0RE0RF_1LB1RC_0LE---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19187_11 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19187_12 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LF_1RE1LD_1LC0RD_1LG1LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RF_1LE1RD_1RC0LD_1RG1RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=1 *)
Lemma sbc7_19187_13 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LF_0LE0LE_0LF0RC_1LG1RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1RF_0RE0RE_0RF0LC_1RG1LA_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=1 *)
Lemma sbc7_19187_14 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LF_1RD0LE_0LF1RC_1LG1RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1RF_1LD0RE_0RF1LC_1RG1LA_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] [1] [0;0;1;1] 15000%N. Qed.
