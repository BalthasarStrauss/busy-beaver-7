(* SBC7_13533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LC_0RF1LG_1LA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RC_0LF1RG_1RA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LE_1RF1LB_0RB0LA_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RE_1LF1RB_0LB0RA_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_0RF1LB_1LA0RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_0LF1RB_1RA0LF_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_0RF1LG_1LA0RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_0LF1RG_1RA0LF_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0LB1LE_0RA0LF_1LA---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_0RB1RE_0LA0RF_1RA---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13533_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0RA1LD_1RF0LD_1RA---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13533_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RA0LD_0LE1RB_1RF1LF_1RA---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13533_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RA0LD_0LE1RB_1RF1LF_1RA---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RD1RC_0LE0LF_0RB0LE_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13533_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE0LD_0RB---_0LB1LF_1LA0LF_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE0RD_0LB---_0RB1RF_1RA0RF_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13533_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE1LD_0RE---_0LB1LF_1LA0LF_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE1RD_0LE---_0RB1RF_1RA0RF_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RF0LD_1RE1LB_1RF---_0RB0LA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0LF0RD_1LE1RB_1LF---_0LB0RA_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13533_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_---0LE_1RF0LB_1LA0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_---0RE_1LF0RB_1RA0LB_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13533_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1RD_---1LA_1RF0LB_1LC0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1LD_---1RA_1LF0RB_1RC0LB_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13533_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0RD_0LA1RE_1LA1RB_1LD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0LD_0RA1LE_1RA1LB_1RD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
