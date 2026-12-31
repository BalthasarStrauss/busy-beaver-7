(* SBC7_13707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13707_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF1LG_0RA0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF1RG_0LA0LE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13707_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF1RG_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF1LG_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13707_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0RE1LF_0LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0LE1RF_0RG1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13707_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0RF1RF_0LG1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0LF1LF_0RG1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13707_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0RF1RG_---1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0LF1LG_---1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13707_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_1RF0RA_---1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_1LF0LA_---1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13707_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LE_0RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RE_0LG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13707_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LE_1RG0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RE_1LG0LA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13707_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_0LF0RE_1RB0RF_0RG1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RB_0RF0LE_1LB0LF_0LG1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13707_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_1LG0RE_1RB1RF_---0LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RB_1RG0LE_1LB1LF_---0RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13707_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LC_1RF1LE_0RF---_0LC0RG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RC_1LF1RE_0LF---_0RC0LG_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13707_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC0RE_0LG---_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13707_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC0RF_0LG0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13707_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC0RG_0LG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13707_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC1RD_0LG0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
