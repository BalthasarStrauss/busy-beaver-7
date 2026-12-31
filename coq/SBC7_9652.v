(* SBC7_9652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9652_00 : ~halts (TM_from_str "1RB1LF_0LB0RC_0LD0RD_0RE1LB_1LF1RG_0LG---_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_9652_01 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1LE0RG_0RA0LF_1LC---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1RE0LG_0LA0RF_1RC---_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9652_02 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1LE0RG_0RA0LF_1LC---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1RE0LG_0LA0RF_1RC---_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9652_03 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1RE0RG_0LA---_1LC0LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1LE0LG_0RA---_1RC0RF_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9652_04 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD0RF_0RE---_0RF1RB_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD0LF_0LE---_0LF1LB_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_9652_05 : ~halts (TM_from_str "1RB1LF_0LB1LC_0RD0LE_1LA1RC_1LF0RA_0LG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_0LD0RE_1RA1LC_1RF0LA_0RG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9652_06 : ~halts (TM_from_str "1RB1LF_0LB1LC_1LD0LE_1RC0LA_0LD1RF_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_1RD0RE_1LC0RA_0RD1LF_0LG---_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9652_07 : ~halts (TM_from_str "1RB1LF_0LB1LC_1LD0LE_1RC0LA_0LD1RF_0RG---_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_1RD0RE_1LC0RA_0RD1LF_0LG---_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9652_08 : ~halts (TM_from_str "1RB1LF_0LB1LC_1LD0RF_0RE---_0RF1RB_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_1RD0LF_0LE---_0LF1LB_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9652_09 : ~halts (TM_from_str "1RB1LF_0LB1LC_1RD---_1RF1RE_1RD0LA_1LE0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9652_10 : ~halts (TM_from_str "1RB1LF_0LB1LC_1RD---_1RF1RE_1RD0LA_1LE0RG_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9652_11 : ~halts (TM_from_str "1RB1LF_0LB1LC_1RD0LE_1LE1RE_0RC1LA_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_1LD0RE_1RE1LE_0LC1RA_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9652_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0LF_1LA0RE_1RD1RE_1LC1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0RD0RF_1RA0LE_1LD1LE_1RC1RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9652_13 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0LG_0LA1RE_0RF0LC_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0RD0RG_0RA1LE_0LF0RC_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9652_14 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0LG_0LA1RE_0RF0LC_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0RD0RG_0RA1LE_0LF0RC_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
