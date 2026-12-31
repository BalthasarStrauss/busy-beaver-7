(* SBC7_13557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13557_00 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RF_1LE0LD_1LA0LG_0RB1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LF_1RE0RD_1RA0RG_0LB1RA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=11 *)
Lemma sbc7_13557_01 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1LF_1LF1LE_0LG0RA_1RF1RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13557_02 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1LA1RE_---0RF_1LD0LC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13557_03 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RE_0RB1LE_1LA1LF_0LG---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD0LE_0LB1RE_1RA1RF_0RG---_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_13557_04 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RA_1RE1LD_0RG1LF_0RB0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_05 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA---_1RD1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_06 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA1LG_1RD1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_07 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA1LG_1RD1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13557_08 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0LB_1LE0LE_0LA0RF_0LC1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0RB_1RE0RE_0RA0LF_0RC1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_09 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RE_0LE0RA_0RF1RC_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_13557_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_0RD1LG_0LE1RD_1LF0RA_1LA1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LD_0LD1RG_0RE1LD_1RF0LA_1RA1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1LB_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13557_12 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1LB_1RF0LE_1LA0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13557_13 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1RC_0LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13557_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1RC_1LE---_1RF0RF_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
