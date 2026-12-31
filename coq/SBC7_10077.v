(* SBC7_10077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10077_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LA1RE_0RF---_0LD0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10077_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LA1RE_0RF---_0LD0LE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10077_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LA1RE_0RF---_0LD0LE_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10077_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LA1RE_0RF---_0LD0LE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LD_0LG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RD_0RG1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LD_1LG1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RD_1RG1RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_10077_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LG_0LD1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RG_0RD1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LG_0LD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RG_0RD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LG_0LD1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RG_0RD1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0LG_0LG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0RG_0RG1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA0RA_0LG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA0LA_0RG1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA1LG_0LD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA1RG_0RD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10077_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA1RA_0LG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA1LA_0RG1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10077_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LG_1RE1RA_0LA0LA_1LE0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10077_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LG_1RE1RA_0LA0LA_1LE0LC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
