(* SBC7_14113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14113_00 : ~halts (TM_from_str "1RB0LF_0LC0RC_---1RD_1RE0RG_1LE1LA_0LD0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_---1LD_1LE0LG_1RE1RA_0RD0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14113_01 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LA0RD_1RE1LB_1LA0RD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0RA0LD_1LE1RB_1RA0LD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14113_02 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LA1RD_0RE1RG_1LC1RA_0RE0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14113_03 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LE0RD_1LA0RD_1RD0LG_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0RE0LD_1RA0LD_1LD0RG_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14113_04 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LE0RD_1LA0RD_1RD0LG_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0RE0LD_1RA0LD_1LD0RG_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14113_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LE0RD_1LA1RB_1RD0LG_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0RE0LD_1RA1LB_1LD0RG_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14113_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1LE1RA_0LA0LG_1RD0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14113_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1LE1RA_0LA1RD_1LG0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14113_08 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1LE1RG_0LA---_0RB0LC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14113_09 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1LE1RG_0LA---_0RD0LC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14113_10 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1LE1RG_0LA---_0RD0LC_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14113_11 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_1RE1RA_0LA1RF_0RG0LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14113_12 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RG1RD_0LE---_0LA1RF_0RG0LC_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14113_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LF1LD_0RE1LC_1LA0RE_0LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RF1RD_0LE1RC_1RA0LE_0RD1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_14113_14 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_1RC---_1LF1RA_1LG0LA_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;1;1;0;1;0] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
