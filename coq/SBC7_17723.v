(* SBC7_17723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17723_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RE_1LG1RE_0RB0LC_0RD---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LE_1RG1LE_0LB0RC_0LD---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17723_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LF1LB_1RC1LB_0RC1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LE_1RF1RB_1LC1RB_0LC1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17723_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_0RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_0LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17723_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_1LB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_1RB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17723_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_1RC1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_1LC1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17723_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LE_1LF1LA_0LC0RE_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RE_1RF1RA_0RC0LE_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17723_06 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_0LA1LF_1LA---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_0RA1RF_1RA---_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_17723_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RA_1RG1LE_1LF---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LA_1LG1RE_1RF---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_17723_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LC1LC_1LD0RF_1RB1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RC1RC_1RD0LF_1LB1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_17723_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_---0LE_1RA1LG_0LE0RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_---0RE_1LA1RG_0RE0LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=1111 *)
Lemma sbc7_17723_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1LG0RE_0LC1RB_1LD1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LG_1RG0LE_0RC1LB_1RD1LF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17723_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LF_1LE1LE_1LA0LE_0RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RF_1RE1RE_1RA0RE_0LG0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17723_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LE1LE_1LA0LE_1RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RE1RE_1RA0RE_1LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17723_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LA_1LC1LE_0LF1LC_1RA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RA_1RC1RE_0RF1RC_1LA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17723_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LD_0LE0LE_1LA1LF_1LC---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RD_0RE0RE_1RA1RF_1RC---_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
