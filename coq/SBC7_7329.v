(* SBC7_7329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_7329_00 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD0LC_0LE0RF_1RE0LB_0RG1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7329_01 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LF1LD_0LE---_1LA1LB_0LE0RG_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RF1RD_0RE---_1RA1RB_0RE0LG_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7329_02 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LF1LD_0LE---_1LA1LB_0RC0RG_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RF1RD_0RE---_1RA1RB_0LC0LG_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7329_03 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LF1RD_0RC1LE_---0RC_0LG0LF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RF1LD_0LC1RE_---0LC_0RG0RF_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7329_04 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE0LD_1LE1LC_0RD1RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7329_05 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE0LD_1LE1LC_1RB1RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7329_06 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE1LD_0LB0LB_1RA0RA_0RG0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=001111 d1a=- *)
Lemma sbc7_7329_07 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE1LD_0LE0LA_0LB0RA_---0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1LE1RD_0RE0RA_0RB0LA_---0LG_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7329_08 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LE0RD_1LF0LC_0LD0LA_0RB---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RE0LD_1RF0RC_0RD0RA_0LB---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7329_09 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LE0RD_1LF0LC_0LD0LA_0RB---_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RE0LD_1RF0RC_0RD0RA_0LB---_1LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7329_10 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB0LG_0LA0LC_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB0RG_0RA0RC_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7329_11 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB0LG_0LA0LC_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB0RG_0RA0RC_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7329_12 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB0RB_0LA0LC_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB0LB_0RA0RC_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7329_13 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB0RB_0LA0LC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB0LB_0RA0RC_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7329_14 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB0RG_0LA0LC_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB0LG_0RA0RC_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
