(* SBC7_17406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17406_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE0RC_1LF0LG_1LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE0LC_1RF0RG_1RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17406_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_---1LD_0LE0LF_1LF1RG_1LA1RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_---1RD_0RE0RF_1RF1LG_1RA1LC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17406_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0RD_1LE1RB_0LC0RA_1LF1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0LD_1RE1LB_0RC0LA_1RF1RA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17406_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1RG_0LA0LF_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1LG_0RA0RF_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17406_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RA_1LA0RC_1LF1LG_0RE0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LA_1RA0LC_1RF1RG_0LE0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17406_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA---_1LF0RA_0LA1LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA---_1RF0LA_0RA1RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17406_06 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA---_1LF1LB_0LA1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA---_1RF1RB_0RA1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_17406_07 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD0RF_0LA0LG_1RA1LC_0LE1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD0LF_0RA0RG_1LA1RC_0RE1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17406_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_1LE0RA_0RC1LF_0LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LA_1RE0LA_0LC1RF_0RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17406_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LB_1RC0RA_0LG0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RB_1LC0LA_0RG0LD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17406_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LA_1LA0LC_0LF0LG_1LD0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1RA_1RA0RC_0RF0RG_1RD0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F C [0] [0] [0;1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17406_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_1LA0LD_1LF1LC_1RG---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LG_1RA0RD_1RF1RC_1LG---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17406_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LG_1LF1LD_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RG_1RF1RD_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17406_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1LF_1LA1RB_1LC0LG_0LB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1RF_1RA1LB_1RC0RG_0RB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17406_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE0LG_1LF1LC_0RD1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE0RG_1RF1RC_0LD1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
