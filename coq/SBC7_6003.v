(* SBC7_6003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6003_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_1LE---_0LB1RG_1RG1LA_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RF1RD_1RE---_0RB1LG_1LG1RA_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6003_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB0RC_1LD0RF_1RA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB0LC_1RD0LF_1LA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6003_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB0RC_1LD0RF_1RA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB0LC_1RD0LF_1LA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6003_03 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB0RF_1LD0RF_1RA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB0LF_1RD0LF_1LA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6003_04 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB0RF_1LD0RF_1RA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB0LF_1RD0LF_1LA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6003_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB1LC_1RF1LC_0RD0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB1RC_1LF1RC_0LD0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6003_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB1LC_1RF1LF_0RD0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB1RC_1LF1RF_0LD0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6003_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0RD_0RE0LE_1LB1RF_0RB1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6003_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_1RA0LF_1LF1RA_0LA1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_1LA0RF_1RF1LA_0RA1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6003_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD0LB_1RA0RD_1RF---_1RG1LD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6003_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD0LB_1RB1RE_1RF---_0RC0RC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6003_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_0LF0LA_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_0RF0RA_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6003_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_0LF0LD_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_0RF0RD_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6003_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_1RB0RB_0LA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_1LB0LB_0RA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6003_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_1RB0RF_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_1LB0LF_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
