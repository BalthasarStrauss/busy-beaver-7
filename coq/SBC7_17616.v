(* SBC7_17616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17616_00 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1RE1LF_0RA1LD_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1LE1RF_0LA1RD_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17616_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RG1LD_1LE1LG_1LF---_1LA1LA_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LG1RD_1RE1RG_1RF---_1RA1RA_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17616_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RG_1RF---_1LC0RD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LG_1LF---_1RC0LD_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17616_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB1LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB1RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17616_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1RF_1LB---_1LG0RB_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1LF_1RB---_1RG0LB_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17616_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE---_1LC0RA_1LD1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA0RD_0LE---_1RC0LA_1RD1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17616_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_1LE---_1RB1LG_0RA1RF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1RD_1RE---_1LB1RG_0LA1LF_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17616_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1RD_0LE1LF_---1LC_1LD0RC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1LD_0RE1RF_---1RC_1RD0LC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17616_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0LE_0RF0LA_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0RE_0LF0RA_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17616_09 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LC_0LA1LE_0LG1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RC_0RA1RE_0RG1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17616_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE0RC_1LF1RD_0LA0LF_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE0LC_1RF1LD_0RA0RF_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17616_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1RE0LA_1LF0RC_1LD0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1LE0RA_1RF0LC_1RD0RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17616_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE1RA_1LB1LC_0LA0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE1LA_1RB1RC_0RA0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17616_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1LA_0RE1LC_1LD1RE_---0RE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD1RA_0LE1RC_1RD1LE_---0LE_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17616_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_1LE1LF_1LF1LF_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_1RE1RF_1RF1RF_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
