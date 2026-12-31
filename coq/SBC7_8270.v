(* SBC7_8270.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8270) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8270_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RE0LD_0RC1LA_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0LE0RD_0LC1RA_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8270_01 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA0RA_0LC0LF_0RA1RE_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA0LA_0RC0RF_0LA1LE_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8270_02 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_0RE1RE_0RC0RF_1RG---_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8270_03 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LD0LC_0LE0LF_1RA---_0LG1RF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1RD0RC_0RE0RF_1LA---_0RG1LF_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8270_04 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LD0LC_1LE0LF_1RB0RG_0LE1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1RD0RC_1RE0RF_1LB0LG_0RE1LF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8270_05 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RA0LB_1RF0RE_0RF1LD_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8270_06 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LE0RA_0LB0RG_0LF---_1RA0LD_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_0RE0LA_0RB0LG_0RF---_1LA0RD_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8270_07 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RD0LB_0RE0LA_1LB1RF_1LA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1LD0RB_0LE0RA_1RB1LF_1RA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8270_08 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RD0LB_0RE0LA_1LB1RF_1LE0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1LD0RB_0LE0RA_1RB1LF_1RE0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8270_09 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RD1RD_0LG0RE_1LF0RB_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1LD1LD_0RG0LE_1RF0LB_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8270_10 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RE0LD_1LB0RF_1LA0RD_1RE1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1LE0RD_1RB0LF_1RA0LD_1LE1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8270_11 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RE0RA_0LB0LF_1LD0RF_1RC0LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8270_12 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LF0RD_---1LE_0RE0RB_0LG0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0RF0LD_---1RE_0LE0LB_0RG0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8270_13 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RF0LD_0LE0RC_1LB---_1RG1LF_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0LF0RD_0RE0LC_1RB---_1LG1RF_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8270_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
