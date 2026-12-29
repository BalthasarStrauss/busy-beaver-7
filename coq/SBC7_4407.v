(* SBC7_4407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_00 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RE1RD_0LE1RF_0RG---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_01 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RE1RD_0RG0RF_0LD---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_02 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RE1RD_0RG1RF_0RG---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_03 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RF0RE_1LD---_0RG1RF_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_04 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RF1RE_1LF---_0RG1RF_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_05 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RF1RE_1RF---_0RG0LD_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_4407_06 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RF1RE_1RF---_0RG1RF_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4407_07 : ~halts (TM_from_str "1RB0LG_1LC0LA_1LD1LB_1RE0RE_1LF1RD_0LC1RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_1RD1RB_1LE0LE_1RF1LD_0RC1LD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4407_08 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD1LC_1RF1RE_1LB0RD_1RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4407_09 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RF1LD_1LE0RG_0LC1RB_0RD---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4407_10 : ~halts (TM_from_str "1RB0LG_1LC0LB_0LA1RD_1LB1RE_0LC1LF_1RB0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RB_0RA1LD_1RB1LE_0RC1RF_1LB0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4407_11 : ~halts (TM_from_str "1RB0LG_1LC0LB_0LA1RD_1LB1RE_1LB1LF_1RB0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RB_0RA1LD_1RB1LE_1RB1RF_1LB0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4407_12 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LD1LA_0LE0RD_0RF0RD_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RB_1RD1RA_0RE0LD_0LF0LD_1LG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4407_13 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4407_14 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE0LD_1RE1LF_0RF1LB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RC_0LE0RD_1LE1RF_0LF1RB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
