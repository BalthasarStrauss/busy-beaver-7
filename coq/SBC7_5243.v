(* SBC7_5243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_5243_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RE0LD_1LC1LG_0RF0RE_1RG1RC_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5243_01 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_0LB0LG_1RF0RE_1RG1RA_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5243_02 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0RC_1LC1LB_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0LC_1RC1RB_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5243_03 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0RC_1LC1LB_0LG0RA_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0LC_1RC1RB_0RG0LA_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5243_04 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0RC_1LC1LE_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0LC_1RC1RE_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5243_05 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0RC_1LC1LE_0LG0RA_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0LC_1RC1RE_0RG0LA_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5243_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_0RD1LB_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_0LD1RB_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5243_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_0RD1LE_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_0LD1RE_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5243_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_0RE1LB_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_0LE1RB_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5243_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LD_1RA0LG_1RE0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RD_1LA0RG_1LE0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5243_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LD_1RA0LG_1RF0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RD_1LA0RG_1LF0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_5243_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1RG_0LC0LE_0RD0RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1LG_0RC0RE_0LD0LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_5243_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1RG_0LC0LE_0RD0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1LG_0RC0RE_0LD0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5243_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1RG_1LC0LB_1LE0RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1LG_1RC0RB_1RE0LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5243_14 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0RD_0RG0LE_0LF1RA_1RD0LD_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
