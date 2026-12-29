(* SBC7_5509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5509_00 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE0LD_1RG1RF_0RA---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5509_01 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE0LG_1RG1RF_0RA---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5509_02 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE0RE_1RG1RF_0RA---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5509_03 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE1RE_1RG1RF_0RA---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5509_04 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE1RG_0RG1RF_0RA---_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5509_05 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1LD_1LE0LG_0LC0RF_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1RD_1RE0RG_0RC0LF_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5509_06 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1LD_1LE1RF_0LC0LG_0RD1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1RD_1RE1LF_0RC0RG_0LD1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5509_07 : ~halts (TM_from_str "1RB0RD_0LC0LC_0LD1LC_1RE0LG_1RF---_0RA1RE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5509_08 : ~halts (TM_from_str "1RB0RD_0LC0LC_0RF1RD_0RE0LG_1LF1RC_1LA0RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5509_09 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LA1RD_0RE0LF_1LC0RC_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RC_1RA1LD_0LE0RF_1RC0LC_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5509_10 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LD0RC_0RE---_1RG0LF_1LE0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5509_11 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LD1LD_1LE1RG_1RF0LC_1RC0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_5509_12 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LE1LD_1RE0LG_0RF0RE_1RA1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_5509_13 : ~halts (TM_from_str "1RB0RD_0LC0LC_1RA1LD_1RE0LF_0RC0RE_1LA1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5509_14 : ~halts (TM_from_str "1RB0RD_0LC0LC_1RA1LD_1RE0LF_0RC0RE_1LA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
