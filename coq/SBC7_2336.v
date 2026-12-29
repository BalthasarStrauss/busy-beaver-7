(* SBC7_2336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2336_00 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1LE_0LB0LA_0RF0RE_0LA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD1RE_0RB0RA_0LF0LE_0RA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2336_01 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RF_0LA1LE_0RA0RA_1RE---_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2336_02 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RF_0LA1LE_0RA0RA_1RE---_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_2336_03 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RF_1RE1LE_1RB1LD_1RG0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_2336_04 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RF_1RE1LE_1RB1LD_1RG1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2336_05 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0LG_1RE---_0LF0LB_1RA1LF_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2336_06 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_0LG0LE_0LC0LF_1LE1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_0RG0RE_0RC0RF_1RE1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2336_07 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_0LG0LE_0LC0LF_1LE1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_0RG0RE_0RC0RF_1RE1RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2336_08 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_0LG0LE_0LC0LF_1LE1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_0RG0RE_0RC0RF_1RE1RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2336_09 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_1LG0LE_0LC0LF_1LE1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_1RG0RE_0RC0RF_1RE1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2336_10 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_1RC0LE_0LC0LF_1LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_1LC0RE_0RC0RF_1RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_2336_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_0RG0LE_---0LF_1RA1LG_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=001101 d1a=- *)
Lemma sbc7_2336_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1LE1LB_0LA0LG_0RE1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1RE1RB_0RA0RG_0LE1LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=001101 d1a=- *)
Lemma sbc7_2336_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1LE1LB_0LA0LG_1RB1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1RE1RB_0RA0RG_1LB1LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2336_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_0LG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_0RG0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
