(* SBC7_7741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7741_00 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LE_0RE0LA_1LB0RA_---0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1RE_0LE0RA_1RB0LA_---0LG_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7741_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1RE_1LE---_0RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1LE_1RE---_0LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7741_02 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_0RF0RE_0LB1LD_1LG1RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_0LF0LE_0RB1RD_1RG1LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7741_03 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_0RF0RE_0LB1RD_1LG1RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_0LF0LE_0RB1LD_1RG1LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7741_04 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_0RF0RE_0LB1RD_1LG1RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_0LF0LE_0RB1LD_1RG1LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7741_05 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_1LE1RD_0LB1RF_0LG0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_1RE1LD_0RB1LF_0RG0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7741_06 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_1LE1RD_1LB0RF_0LB0LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_1RE1LD_1RB0LF_0RB0RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7741_07 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD0LE_1LE1RC_0LB0RB_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD0RE_1RE1LC_0RB0LB_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7741_08 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD---_0RE1LF_1LB0RF_1RD0LG_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD---_0LE1RF_1RB0LF_1LD0RG_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7741_09 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD---_1LE1LE_0LB0RG_1LD1RE_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD---_1RE1RE_0RB0LG_1RD1LE_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7741_10 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD0LG_0LE0LC_1LA0RA_0LE1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD0RG_0RE0RC_1RA0LA_0RE1LF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7741_11 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LB_1LE0RE_1RB0LC_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RB_1RE0LE_1LB0RC_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_7741_12 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LB_1RE0LG_1RC1RB_---0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RB_1LE0RG_1LC1LB_---0LG_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_7741_13 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LB_1RE0LG_1RC1RB_---1RD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RB_1LE0RG_1LC1LB_---1LD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_7741_14 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD---_0RA0RE_0RF0LF_1LB1RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD---_0LA0LE_0LF0RF_1RB1LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
