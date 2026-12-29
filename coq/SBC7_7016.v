(* SBC7_7016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7016_00 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RE1LD_0LB0LF_1LF1RB_1LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LE1RD_0RB0RF_1RF1LB_1RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7016_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LE0LD_0RE---_0RF0LG_1LG1RE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_0RE0RD_0LE---_0LF0RG_1RG1LE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7016_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7016_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_7016_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD0LC_1RE0LG_---0RF_1RE0RA_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD0RC_1LE0RG_---0LF_1LE0LA_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_7016_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD0LC_1RE0LG_---0RF_1RE0RA_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD0RC_1LE0RG_---0LF_1LE0LA_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_7016_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD0LC_1RE0LG_---0RF_1RE0RA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD0RC_1LE0RG_---0LF_1LE0LA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7016_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1RD_0RE1LE_0RC0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7016_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1RD_0RE1LE_0RC0RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1LD_0LE1RE_0LC0LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7016_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1RD_0RE1LE_1LD0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7016_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1LD_1RE---_0RC0LF_0LG0RD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1RD_1LE---_0LC0RF_0RG0LD_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7016_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_0LD0RB_1LF0RE_0RF---_1RD0LG_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7016_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_0LG1RD_0RE0LF_1RA0RC_1RE1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7016_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_0LA0LF_0RE1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7016_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_0LA0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
