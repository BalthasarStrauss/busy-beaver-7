(* SBC7_7030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7030_00 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1LE1RB_0RF0RD_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1RE1LB_0LF0LD_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7030_01 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1RD1LE_1LC0LF_0LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1LD1RE_1RC0RF_0RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7030_02 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RD1LD_0LE1LE_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_1LD1RD_0RE1RE_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7030_03 : ~halts (TM_from_str "1RB1LA_1LB1LC_0LD1RD_1LE0RG_1LF0RF_0RA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_0RD1LD_1RE0LG_1RF0LF_0LA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7030_04 : ~halts (TM_from_str "1RB1LA_1LB1LC_0LD1RG_1LE---_1LF0RF_0LG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_0RD1LG_1RE---_1RF0LF_0RG0RC_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7030_05 : ~halts (TM_from_str "1RB1LA_1LB1LC_0LD1RG_1LE---_1LF0RF_0RA0LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_0RD1LG_1RE---_1RF0LF_0LA0RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7030_06 : ~halts (TM_from_str "1RB1LA_1LB1LC_0LD1RG_1LE---_1LF0RF_0RA0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_0RD1LG_1RE---_1RF0LF_0LA0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7030_07 : ~halts (TM_from_str "1RB1LA_1LB1LC_1LD0RF_1RE1LE_0LG0RA_---1RE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_1RD0LF_1LE1RE_0RG0LA_---1LE_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_08 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1LE1RD_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_09 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1LE1RD_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_10 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1RD0LE_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_11 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1RD0LE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_12 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1RD1RD_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7030_13 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF---_1RD1RD_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7030_14 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD0RB_1LG0RE_0RF1RA_0RD0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
