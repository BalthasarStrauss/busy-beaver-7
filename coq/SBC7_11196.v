(* SBC7_11196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11196_00 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_1LB1LE_1LG1LA_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_1RB1RE_1RG1RA_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11196_01 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_1LB1LE_1LG1RF_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_1RB1RE_1RG1LF_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11196_02 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD1LE_1LB1LE_1LG1RF_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD1RE_1RB1RE_1RG1LF_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11196_03 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0RA_1LE---_0LB1LB_1LG0RA_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_1LD0LA_1RE---_0RB1RB_1RG0LA_1LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11196_04 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LC0RD_1LE0RA_1LF---_1LB0LB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RG_0RC0LD_1RE0LA_1RF---_1RB0RB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11196_05 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_1LB1LE_1LF1RC_---1LD_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_1RB1RE_1RF1LC_---1RD_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_11196_06 : ~halts (TM_from_str "1RB1RC_1RC1RA_0RD0RA_1RE---_0LF0LF_1RA0LG_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_11196_07 : ~halts (TM_from_str "1RB1RC_1RC1RA_0RD0RG_1LC0LE_1LF0RA_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11196_08 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RF_1LE1LE_1LA0LD_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11196_09 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RG_1RE1LF_0LD---_1LA0LD_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11196_10 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11196_11 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11196_12 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11196_13 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_1RF0LC_0LB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11196_14 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1LA0LE_---1LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
