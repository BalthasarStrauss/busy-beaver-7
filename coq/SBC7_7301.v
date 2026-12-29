(* SBC7_7301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7301_00 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF1RD_0RE1LE_1LD0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7301_01 : ~halts (TM_from_str "1RB1LB_1LA1RC_---0LD_1RE1LC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7301_02 : ~halts (TM_from_str "1RB1LB_1LA1RC_1RD0RD_1RA1RE_1LF0LG_---0LE_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7301_03 : ~halts (TM_from_str "1RB1LB_1LA1RC_1RD0RD_1RA1RE_1LF0LG_---0LE_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_7301_04 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD0LA_1LE0RG_1RF1LB_1RD1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD0RA_1RE0LG_1LF1RB_1LD1LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7301_05 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LA_1LE0RF_1RD0LA_1RA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RA_1RE0LF_1LD0RA_1LA1LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7301_06 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LA_1LE0RF_1RD0LG_1RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RA_1RE0LF_1LD0RG_1LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7301_07 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LA_1LE0RF_1RD1LG_1RA1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RA_1RE0LF_1LD1RG_1LA1LE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7301_08 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LA_1LE0RF_1RD1RG_1RA1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RA_1RE0LF_1LD1LG_1LA1LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7301_09 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LA_1LE0RG_1RF---_1LC0RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RA_1RE0LG_1LF---_1RC0LG_1LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_7301_10 : ~halts (TM_from_str "1RB1LB_1LB1RC_1RG1LD_---0LE_1LF0LA_0LC0RB_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB1LC_1LG1RD_---0RE_1RF0RA_0RC0LB_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7301_11 : ~halts (TM_from_str "1RB1LB_1LC---_0LE0LD_1LC0LA_1RF1LE_1RG0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0RE0RD_1RC0RA_1LF1RE_1LG0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7301_12 : ~halts (TM_from_str "1RB1LB_1LC---_0LE0RD_1LF0LC_0LD0LA_0RG1RF_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0RE0LD_1RF0RC_0RD0RA_0LG1LF_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7301_13 : ~halts (TM_from_str "1RB1LB_1LC---_0LF1RD_0RC1RE_0RF0RB_1LG0RC_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7301_14 : ~halts (TM_from_str "1RB1LB_1LC---_0LG1RD_0RA0RE_0LF0RC_0RB0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0RG1LD_0LA0LE_0RF0LC_0LB0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
