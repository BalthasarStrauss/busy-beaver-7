(* SBC7_7212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7212_00 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LF1RD_0LE---_0LA0RF_1RG1LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1RF1LD_0RE---_0RA0LF_1LG1RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7212_01 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RD0RC_1LE0RA_1LG0LF_0LE---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LD0LC_1RE0LA_1RG0RF_0RE---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_02 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RD0RC_1LE0RA_1LG0LF_0LE---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LD0LC_1RE0LA_1RG0RF_0RE---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_03 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RD0RC_1LE0RA_1LG0LF_0LE---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LD0LC_1RE0LA_1RG0RF_0RE---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_04 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RE0RD_1RE0RA_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LE0LD_1LE0LA_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_05 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RE0RD_1RE1LB_1LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LE0LD_1LE1RB_1RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_06 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RE0RD_1RE1RA_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LE0LD_1LE1LA_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7212_07 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RE1LD_0RA0LD_0RF0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7212_08 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RE1LD_0RA0LD_0RF0RG_1LD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_09 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RA0RD_1RE1RC_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LA0LD_1LE1LC_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7212_10 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7212_11 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7212_12 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_13 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE0RB_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE0LB_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7212_14 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
