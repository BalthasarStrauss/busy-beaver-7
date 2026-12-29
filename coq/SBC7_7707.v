(* SBC7_7707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_7707_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RE_1LB0LF_1RA0LA_0LG0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LE_1RB0RF_1LA0RA_0RG0LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7707_01 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD0LG_1LE1RD_1LB1LF_1LE0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD0RG_1RE1LD_1RB1RF_1RE0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7707_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD0RB_1RG0LE_0LF---_1LA0LE_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0LG_1RE1LF_1LD1RE_1LB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0RG_1LE1RF_1RD1LE_1RB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7707_05 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RF_1LE1LG_1RB0LC_1RB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LF_1RE1RG_1LB0RC_1LB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_06 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RG_1RE1LF_1LD1RE_1LB0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LG_1LE1RF_1RD1LE_1RB0RD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RB_1LE---_1LF1RE_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LB_1RE---_1RF1LE_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_08 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RB_1RE---_1LF1RE_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LB_1LE---_1RF1LE_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_09 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RG_1RE1LF_1LD1RE_1LB0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LG_1LE1RF_1RD1LE_1RB0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_7707_10 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LG_1RF1RE_---0RD_1RB0RB_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7707_11 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0RE_1RE0LE_0RG0LF_0LD---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7707_12 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0RG_1RF0LE_1LA0LE_0RA0RF_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_0RE0RG_1LF1RB_0LE1LA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB---_0LE0LG_1RF1LB_0RE1RA_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7707_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_1LE1RB_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB---_1RE1LB_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
