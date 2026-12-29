(* SBC7_3612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3612_00 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA1LD_0LE1LF_0RA1LD_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_0LA1RD_0RE1RF_0LA1RD_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3612_01 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA1LD_0LE1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_0LA1RD_0RE1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3612_02 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RD1LD_0RE1RA_1RG1LF_1RD0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_3612_03 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RF0LD_0LE1RG_1RD1LC_0RD1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3612_04 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RF1LD_1RE0RB_1RC0LA_0RG---_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3612_05 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD1LC_0LE0LB_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD1RC_0RE0RB_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3612_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD1LC_0LE0LB_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD1RC_0RE0RB_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3612_07 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RA0RD_1RF0RB_0LF1LE_0RG1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3612_08 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RA0RD_1RF0RB_0LF1LE_1RG1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3612_09 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD0LB_0LF0LA_1RC0RD_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3612_10 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE0LD_1RA0LG_1RF0RA_0RD---_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3612_11 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE1RD_---0RE_1LF0RA_0LG0RE_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3612_12 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE1RD_---0RE_1LF0RA_0LG1LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3612_13 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RG1LD_0RA0RB_1LF1LF_1LA1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3612_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0RB_1LA0RG_1LF1LG_0LD0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_---0LB_1RA0LG_1RF1RG_0RD0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
