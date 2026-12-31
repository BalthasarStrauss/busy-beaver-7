(* SBC7_14382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14382_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE0LD_1LA---_1LF1RF_0LA1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE0RD_1RA---_1RF1LF_0RA1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE0LD_1LE---_1LA0LF_0LC0RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE0RD_1RE---_1RA0RF_0RC0LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE0LD_1LE1LF_1LB0RF_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE0RD_1RE1RF_1RB0LF_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE0LD_1RE1LF_0RF0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE0RD_1LE1RF_0LF0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14382_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RF0RD_1RA0RE_1LA---_1LA1RC_1LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE1LD_0RB---_1RD1LF_1LG0LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE1RD_0LB---_1LD1RF_1RG0RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE1LD_0RB---_1RD1LF_1LG0LA_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE1RD_0LB---_1LD1RF_1RG0RA_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LF1RD_0RB0LE_0LA0RB_1RD1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RF1LD_0LB0RE_0RA0LB_1LD1RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LF1RD_0RB1RE_0LF1LA_1RD1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RF1LD_0LB1LE_0RF1RA_1LD1RB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14382_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LG1RD_1RF0LE_0LA0RD_1LA1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RG1LD_1LF0RE_0RA0LD_1RA1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14382_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0LD_0LE---_1LF0RC_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LA0RD_0RE---_1RF0LC_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14382_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0RD_1RB1LE_0LF---_0LB0LA_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_1LE0LD_1RF1RA_0LE0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_13 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RG0LD_1RE0LA_0RF0LB_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14382_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
