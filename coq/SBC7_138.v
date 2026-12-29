(* SBC7_138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_138_00 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LC_0RG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RC_0LG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_138_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LG_---0RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RG_---0LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_138_02 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0LE_0RC1LD_1LF0RF_1RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0RE_0LC1RD_1RF0LF_1LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_138_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_138_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RF1RE_0RB1LF_1RG0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_138_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_0RA1RF_0RD0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_0LA1LF_0LD0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_138_06 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_138_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_138_08 : ~halts (TM_from_str "1RB0LB_0LC0LG_1LF0RD_1RE---_1RF1RA_1RC0RB_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1RF0LD_1LE---_1LF1LA_1LC0LB_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_138_09 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_138_10 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_1RF0LF_1LC1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_1LF0RF_1RC1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_138_11 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RG1LD_1LE1LE_1LF1LB_1LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LG1RD_1RE1RE_1RF1RB_1RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_138_12 : ~halts (TM_from_str "1RB0LB_0LC0RC_0RD1RC_1LE0RA_0LF---_1LC1LG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_138_13 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RF1RE_1LC0RG_1RB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RC_0LF1LE_1RC0LG_1LB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_138_14 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RF1RE_1LC0RG_1RB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RC_0LF1LE_1RC0LG_1LB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
