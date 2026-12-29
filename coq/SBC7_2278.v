(* SBC7_2278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2278_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1LB_1RE1LG_0RB1LE_0LD1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD1RB_1LE1RG_0LB1RE_0RD1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2278_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1LB_1RE1LG_0RF1LB_1LC1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD1RB_1LE1RG_0LF1RB_1RC1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_2278_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0RC---_1LA1LE_1RG0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0LC---_1RA1RE_1LG0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_2278_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0RC---_1LA1LE_1RG0RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0LC---_1RA1RE_1LG0LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_2278_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0RC---_1LA1LE_1RG1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0LC---_1RA1RE_1LG1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_2278_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0RC---_1LA1LE_1RG1RB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0LC---_1RA1RE_1LG1LB_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_2278_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0RC---_1LA1LE_1RG1RB_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0LC---_1RA1RE_1LG1LB_1RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2278_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LB0LA_0RA1RB_0RA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RB0RA_0LA1LB_0LA1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2278_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2278_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2278_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2278_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0RD_1RF1LC_0LD0RD_1RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_2278_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0RD_1RF1LC_0LD0RD_1RG0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2278_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_---0LA_0RF1LB_1LG0RC_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_---0RA_0LF1RB_1RG0LC_1LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2278_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_---0LA_0RF1LB_1LG0RF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_---0RA_0LF1RB_1RG0LF_1LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
