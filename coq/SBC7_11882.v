(* SBC7_11882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11882_00 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11882_01 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RB1LA_1RE1LE_0RA1LB_0RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RD_1LB1RA_1LE1RE_0LA1RB_0LG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11882_02 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_0LC1LD_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11882_03 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_0LC1LD_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11882_04 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_0LC1LE_0RA---_0RG0LB_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11882_05 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_0LC1RF_0RA---_0RG0LB_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11882_06 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_1RE0LG_1RA1LE_0RB0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11882_07 : ~halts (TM_from_str "1RB1RF_0LC0LE_0LD1LC_1LE0RE_0RA0LE_1RG---_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110010 d1=100010 d1a=- *)
Lemma sbc7_11882_08 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RA0RD_1RE---_0LF1RC_1LB1LG_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;0;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_11882_09 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RF0RD_1RE0LB_1LC1RG_1LB0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_11882_10 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RF0RD_1RE0LB_1LC1RG_1LB1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11882_11 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RF1LD_1LE0LG_0LC1LB_0RA1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RE_1LF1RD_1RE0RG_0RC1RB_0LA1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11882_12 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RF1LD_1LE0RE_0LC1LG_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RE_1LF1RD_1RE0LE_0RC1RG_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11882_13 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11882_14 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
