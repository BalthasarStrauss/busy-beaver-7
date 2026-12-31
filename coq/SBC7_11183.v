(* SBC7_11183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11183_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_1RG1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_1LG1LD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11183_01 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LG0RA_0RB1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RG0LA_0LB1LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11183_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LG0RA_0RB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RG0LA_0LB1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11183_03 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LG0RA_0RD1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RG0LA_0LD1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11183_04 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LG0RA_0RG1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RG0LA_0LG1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11183_05 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD---_1RG1LE_0RE0LF_0RG1LD_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11183_06 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD---_1RG1LE_1RE0LF_0RG1LD_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11183_07 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD---_1RG1LE_1RE0LF_0RG1LD_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11183_08 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0LF_1RB0LE_1LC0LE_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_11183_09 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0LF_1RB0LE_1LC1LF_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=011 *)
Lemma sbc7_11183_10 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11183_11 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1LG0LE_0RC0LF_0LB---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11183_12 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1LG0LE_1RD0LF_0LB---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11183_13 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1RG0LE_0RC0LF_0LB---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11183_14 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1RG0LE_1RD0LF_0LB---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
