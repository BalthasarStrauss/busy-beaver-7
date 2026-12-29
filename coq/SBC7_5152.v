(* SBC7_5152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5152_00 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5152_01 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5152_02 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5152_03 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5152_04 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5152_05 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5152_06 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5152_07 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_5152_08 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE1RF_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5152_09 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_0RE1RA_1LA---_0LG1LF_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5152_10 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_1RE1RA_1LF---_0LG1LF_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5152_11 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_1RE1RA_1LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5152_12 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1LB1LC_0RD0LA_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE1RD_1RB1RC_0LD0RA_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5152_13 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1LB1LC_0RD0LA_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE1RD_1RB1RC_0LD0RA_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5152_14 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1LB1RE_0RD0LA_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE1RD_1RB1LE_0LD0RA_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
