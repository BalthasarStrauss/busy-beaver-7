(* SBC7_3787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3787_00 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE1LD_0LB0LA_1LA1RG_1LC---_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LE1RD_0RB0RA_1RA1LG_1RC---_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3787_01 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE1LD_0LB0LA_1LA1RG_1LC---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LE1RD_0RB0RA_1RA1LG_1RC---_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3787_02 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE1RD_1RE---_1LA0RF_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3787_03 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RF1LD_1RE1RD_---1LA_0RG0LB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LF1RD_1LE1LD_---1RA_0LG0RB_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3787_04 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG0LD_0LE0RC_1RF---_1LA1RB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3787_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3787_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3787_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3787_08 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3787_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_---0LD_1RE1RE_1RF0RG_1LA1LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3787_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0LA_1RA0RG_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3787_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0LF_1RA0RG_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3787_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE1RE_1RA0RG_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3787_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1RD_1RE---_1LA0RF_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3787_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1RD_1RE0RF_1LA1LC_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
