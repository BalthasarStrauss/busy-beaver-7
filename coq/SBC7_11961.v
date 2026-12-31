(* SBC7_11961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11961_00 : ~halts (TM_from_str "1RB1RF_0RC0RD_1RD1RG_1RE0RC_1LA0LF_1LE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11961_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1RD1RG_1RE0RC_1LA0LF_1RF1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001011 d1a=001 *)
Lemma sbc7_11961_02 : ~halts (TM_from_str "1RB1RF_0RC0RE_0LD0RA_1LE---_0LG0RA_1LF0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_0RD0LA_1RE---_0RG0LA_1RF0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=011001 d1a=- *)
Lemma sbc7_11961_03 : ~halts (TM_from_str "1RB1RF_0RC0RE_0LD0RA_1LE---_0LG1LB_1LF0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_0RD0LA_1RE---_0RG1RB_1RF0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11961_04 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1RE0RG_1LA1LG_0RD0LG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_11961_05 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD0LD_1LE---_1RF0LF_1RA1LG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=1 *)
Lemma sbc7_11961_06 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0LC_0RC0LE_1RF1LG_1RA---_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11961_07 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0RA_1LE---_0LG0RF_0RE0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0LA_1RE---_0RG0LF_0LE0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11961_08 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11961_09 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11961_10 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD1LE_0LE0RA_1LC0LE_---0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11961_11 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD1LE_1RE0RA_1LC0LE_---0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11961_12 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD1LG_0LE---_0RF1LE_1RA0LG_1LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11961_13 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LD0RG_0RE0LA_1LA---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11961_14 : ~halts (TM_from_str "1RB1RF_0RC0RF_0RD0RB_1RE1RA_0LA1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
