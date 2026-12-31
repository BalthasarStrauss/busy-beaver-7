(* SBC7_10397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10397_00 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LB_1RF0RE_1LB0RB_0LD0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RB_1LF0LE_1RB0LB_0RD0LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10397_01 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_0LC1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_0RC1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10397_02 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_0RC1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_0LC1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_10397_03 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_1LA1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_1RA1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10397_04 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_1LC1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_1RC1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10397_05 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LE1RD_0LA0RE_1LF1RB_0RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RE1LD_0RA0LE_1RF1LB_0LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_10397_06 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LF0RD_1RC0RE_1RF1RD_1LA0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10397_07 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LF1RD_0LA0RE_0RC0RB_0LD0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RF1LD_0RA0LE_0LC0LB_0RD0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10397_08 : ~halts (TM_from_str "1RB1LG_1LC1LD_1RE0LD_1LC1RF_0LE1RA_0RA0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10397_09 : ~halts (TM_from_str "1RB1LG_1LC1LE_---1LD_1RE1RG_1RF0LB_0RA1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10397_10 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10397_11 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10397_12 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10397_13 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LA1RD_0RE0LC_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RA1LD_0LE0RC_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10397_14 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LD1LC_0RE0LB_1LA1RF_1RE1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RD1RC_0LE0RB_1RA1LF_1LE1LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
