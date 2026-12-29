(* SBC7_3839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3839_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB1LA_1LE1RG_0RD0RF_0RB1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3839_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE1LD_1LB1RE_0RD1LA_0RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1LE1RD_1RB1LE_0LD1RA_0LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3839_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RG0LD_1LE1LA_1RC0RF_0RB1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3839_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RD_0RF0RA_0RG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3839_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1LC---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3839_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1LC---_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3839_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1LE---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3839_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1RB---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3839_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3839_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RC0LD_1LA0RF_1RD---_1RG1LC_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3839_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RE0RD_1RC---_1LA0LC_1LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_0LE0LD_1LC---_1RA0RC_1RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3839_11 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LC---_1LG1RC_0RB1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3839_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0RB1RG_1RC---_1LA0LD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=011 d1a=- *)
Lemma sbc7_3839_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_1LE0LG_1LC1RA_---0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1RA1RD_1RE0RG_1RC1LA_---0LA_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3839_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0RB_1RB1LF_1RA0RG_1RC0LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
