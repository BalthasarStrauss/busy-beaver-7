(* SBC7_1595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1595_00 : ~halts (TM_from_str "1RB0LB_1LC0LE_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1595_01 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF0LD_1LA0RB_0LG1RC_1RD1RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1595_02 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF1LD_1LA---_0RB1RC_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LF1RD_1RA---_0LB1LC_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1595_03 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF1LD_1LA---_1LA1RC_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LF1RD_1RA---_1RA1LC_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1595_04 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF1LD_1LA---_1LA1RC_1RG0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LF1RD_1RA---_1RA1LC_1LG0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1595_05 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0LD_1LA0RG_0RF1RE_1LD1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0RD_1RA0LG_0LF1LE_1RD1LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=011101 d1a=- *)
Lemma sbc7_1595_06 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA1LD_0RA1LG_---1RF_0RD0RA_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1595_07 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0RC_1LB0RC_1LF1RA_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0LC_1RB0LC_1RF1LA_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1595_08 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RE1LD_0LB0RC_0RF0RE_1RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1595_09 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RE1RD_---1LA_0LA0RF_1RG1RC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1595_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_---0LD_1RE1RF_1RB1LA_0LG0RD_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_---0RD_1LE1LF_1LB1RA_0RG0LD_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_1595_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LD0RD_1RA1RE_1LA0RF_1LG0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1595_12 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LE1RD_0RG1RE_0LB0RC_1RC1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1595_13 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LF0RD_0LG1RE_0RC---_0LG1RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1RF0LD_0RG1LE_0LC---_0RG1LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1595_14 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_0LA1RC_1LA1LD_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_0RA1LC_1RA1RD_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
