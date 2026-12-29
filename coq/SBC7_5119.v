(* SBC7_5119.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5119) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5119_00 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD1RG_1RE1LC_0RF0RE_1LC1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5119_01 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD1RG_1RE1LF_0RF0LC_1LC0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD1LG_1LE1RF_0LF0RC_1RC0LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5119_02 : ~halts (TM_from_str "1RB0RC_0LA1LE_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5119_03 : ~halts (TM_from_str "1RB0RC_0LA1LE_1LD0RG_1RD1LB_0LD1LF_1RC---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_1RD0LG_1LD1RB_0RD1RF_1LC---_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5119_04 : ~halts (TM_from_str "1RB0RC_0LA1LE_1RD1RC_1LB0RC_1LF1LG_0LD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_1LD1LC_1RB0LC_1RF1RG_0RD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_5119_05 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD---_0LE1RA_1RF0LG_1LE0LE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_0LD---_0RE1LA_1LF0RG_1RE0RE_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5119_06 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD---_1LE1RA_0LF0LF_1LG0LE_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_0LD---_1RE1LA_0RF0RF_1RG0RE_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5119_07 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD---_1LE1RA_0LF0RA_1LG0LE_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_0LD---_1RE1LA_0RF0LA_1RG0RE_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5119_08 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD---_1LE1RA_0LF1LF_1LG0LE_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_0LD---_1RE1LA_0RF1RF_1RG0RE_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_5119_09 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD0LE_1RE1RA_1LB1LG_0LG0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_0LD0RE_1LE1LA_1RB1RG_0RG0RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5119_10 : ~halts (TM_from_str "1RB0RC_0LA1LF_1LD0RF_1LE---_1LF0LD_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1RD0LF_1RE---_1RF0RD_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5119_11 : ~halts (TM_from_str "1RB0RC_0LA1LF_1LD1RA_1LE0RF_1LF0LG_1RA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1RD1LA_1RE0LF_1RF0RG_1LA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5119_12 : ~halts (TM_from_str "1RB0RC_0LA1LF_1LD1RA_1LE0RF_1LF1LG_1RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1RD1LA_1RE0LF_1RF1RG_1LA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5119_13 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LD0LG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RD0RG_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5119_14 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LD0LG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RD0RG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
