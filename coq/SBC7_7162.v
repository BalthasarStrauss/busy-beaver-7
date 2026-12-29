(* SBC7_7162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7162_00 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LG_0RA1LE_0LF0RD_1LC0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RG_0LA1RE_0RF0LD_1RC0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7162_01 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LG_1RB1LE_0LF0RD_1LC0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RG_1LB1RE_0RF0LD_1RC0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_7162_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LG_1RF1LE_1LC0LE_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RG_1LF1RE_1RC0RE_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7162_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1RC0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LB_1RD1RE_1LC0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7162_04 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RB_0LF1LE_0LG1LF_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LB_0RF1RE_0RG1RF_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7162_05 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RB_0LF1LE_1LG1LF_0LA0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LB_0RF1RE_1RG1RF_0RA0RE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7162_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1LB_1LE1RA_0LF1LC_0LG0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB1RB_1RE1LA_0RF1RC_0RG0RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7162_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1LB_1LE1RA_0LF1LC_0LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB1RB_1RE1LA_0RF1RC_0RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7162_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1LF_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7162_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LC1LD_0RA0LE_1LF---_0LG0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RC1RD_0LA0RE_1RF---_0RG0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7162_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LC1LD_0RA0LE_1LF---_0LG0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RC1RD_0LA0RE_1RF---_0RG0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7162_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LC1LD_0RA0LE_1LF---_1RF0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RC1RD_0LA0RE_1RF---_1LF0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_7162_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD---_1RF0LE_1LD1LA_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=01 *)
Lemma sbc7_7162_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LD1LA_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7162_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG0RD_0LA0RB_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG0LD_0RA0LB_0LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
