(* SBC7_17488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17488_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1RD_1LD1LA_0RD1LA_1LE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1LD_1RD1RA_0LD1RA_1RE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17488_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RA_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LA_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17488_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LG1LD_1LA0RC_1LB0RD_0LD1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RG1RD_1RA0LC_1RB0LD_0RD1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17488_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LG1LD_1LA0RC_1LF0RD_0LD1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RG1RD_1RA0LC_1RF0LD_0RD1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17488_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RA_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LA_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17488_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC---_1RF0LC_0LG0RE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC---_1LF0RC_0RG0LE_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17488_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RB_1RE0LG_1LA0RB_1LD---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LB_1LE0RG_1RA0LB_1RD---_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17488_07 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1LD_1LE0RB_1LA1LF_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1RD_1RE0LB_1RA1RF_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A G E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17488_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LF0LD_0RE0LF_1RF---_0RB1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1RF0RD_0LE0RF_1LF---_0LB1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17488_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA0LG_1LG---_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA0RG_1RG---_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17488_10 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0LA_0RE---_1LF0LA_0LG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0RA_0LE---_1RF0RA_0RG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17488_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RF_1LE---_0LA1LD_0LB1RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LF_1RE---_0RA1RD_0RB1LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17488_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA0LC_0RG---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA0RC_0LG---_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17488_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA1LC_0RG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA1RC_0LG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17488_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RG_1LE0RA_1LA1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD1LG_1RE0LA_1RA1RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
