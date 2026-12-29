(* SBC7_1935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1935_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD1RE_0LE0LE_1RG1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1935_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD1RE_0LE0RF_1RG1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1935_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD1RE_0LE1LC_1RG1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1935_03 : ~halts (TM_from_str "1RB0LC_0RC1LA_0LD1RF_1LE0RE_0RG0LF_1LA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_0RD1LF_1RE0LE_0LG0RF_1RA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1935_04 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RD_0LE0RB_1RB1LF_0LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LD_0RE0LB_1LB1RF_0RG---_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1935_05 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE0LG_1RB1LC_1RC1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE0RG_1LB1RC_1LC1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1935_06 : ~halts (TM_from_str "1RB0LC_0RC1LB_0LD0LC_1LE0RE_0RG0LF_1LA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RB_0RD0RC_1RE0LE_0LG0RF_1RA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1935_07 : ~halts (TM_from_str "1RB0LC_0RC1LB_0RD0RG_1LE1RA_0LF---_0LA0RA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1935_08 : ~halts (TM_from_str "1RB0LC_0RC1LC_0LD0RF_1LE---_1LA0RA_1RG1LF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_0RD0LF_1RE---_1RA0LA_1LG1RF_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1935_09 : ~halts (TM_from_str "1RB0LC_0RC1LC_0RD0RE_1LE1RG_0LF1RB_0LA0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1935_10 : ~halts (TM_from_str "1RB0LC_0RC1LC_0RD0RE_1LE1RG_0LF1RB_0LA1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1935_11 : ~halts (TM_from_str "1RB0LC_0RC1LC_0RD0RG_1LE1RA_0LF---_0LA0RA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1935_12 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD0RD_1LE1LF_1LB0LD_1RG0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD0LD_1RE1RF_1RB0RD_1LG0LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1935_13 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1RF_1LE1LA_1LB0LD_---0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1LF_1RE1RA_1RB0RD_---0LG_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1935_14 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_---0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_---0LG_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
