(* SBC7_3593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3593_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RF0LE_1LA0LA_1RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3593_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RF0LE_1LA0LC_1RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3593_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RF0LE_1LA0LE_1RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3593_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_0RG1LA_0LC0RD_1RD---_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3593_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_0RG1RC_0LG1LA_0LA---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3593_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_0RG1RC_0LG1LA_0LA---_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_3593_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LE_1RA0LB_0RD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RE_1LA0RB_0LD0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3593_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LE_1RA0LB_0RD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RE_1LA0RB_0LD1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3593_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LE_1RA0LB_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RE_1LA0RB_1LA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3593_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LE_1RA0LB_1RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RE_1LA0RB_1LA1LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3593_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LE_1RA0LB_1RA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RE_1LA0RB_1LA1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3593_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LG_1RA0LB_1RA1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RG_1LA0RB_1LA1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3593_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0LE1LG_1RA0LB_1RA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0RE1RG_1LA0RB_1LA1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3593_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0RA0LC_1RD0RD_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3593_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_1LE0RD_1RB0LG_0RA0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_1RE0LD_1LB0RG_0LA0LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
