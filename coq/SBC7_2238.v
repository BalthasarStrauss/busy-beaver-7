(* SBC7_2238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2238_00 : ~halts (TM_from_str "1RB0LC_1LB1LC_0LD1RF_1LE0RG_1LA0RA_0LE0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_0RD1LF_1RE0LG_1RA0LA_0RE0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2238_01 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1LE_1LA0LG_0RF0RA_0LE1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1RE_1RA0RG_0LF0LA_0RE1LF_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2238_02 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA0LF_0LD0RC_0RG---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA0RF_0RD0LC_0LG---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2238_03 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA0RA_0LF0RC_1LG0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA0LA_0RF0LC_1RG0LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2238_04 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LF_0LD0RC_0RG---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RF_0RD0LC_0LG---_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2238_05 : ~halts (TM_from_str "1RB0LC_1LB1RA_1LC1LD_0LE0LA_1LF0RE_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1LA_1RC1RD_0RE0RA_1RF0LE_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2238_06 : ~halts (TM_from_str "1RB0LC_1LB1RA_1LC1LD_1LE0LA_1LF0RG_0RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1LA_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_2238_07 : ~halts (TM_from_str "1RB0LC_1LB1RA_1LF1LD_1LA0RE_0RF0LD_1RG---_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2238_08 : ~halts (TM_from_str "1RB0LC_1LB1RC_---1LD_1RF0LE_0RF1RG_1LG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2238_09 : ~halts (TM_from_str "1RB0LC_1LB1RC_0LF1LD_0RE1LE_1LC0RC_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1LC_0RF1RD_0LE1RE_1RC0LC_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2238_10 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_0LE---_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2238_11 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RF1LD_0LA1RE_---0RB_1LD1RG_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2238_12 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RD1LA_1LE---_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2238_13 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RD1LA_1RE---_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2238_14 : ~halts (TM_from_str "1RB0LC_1LC---_0LA0LD_1RE1LG_0RF1LF_0RB0RG_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RA0RD_1LE1RG_0LF1RF_0LB0LG_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.
