(* SBC7_4223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4223_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1RG_1RE1RF_0LA---_0LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4223_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1RG_1RE1RF_0LD---_0LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4223_02 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RB_1LE0RA_0LA0RC_1LE0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4223_03 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RB_1LE0RA_1LA---_1LG1LE_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4223_04 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RG_1LE0RF_0LA---_1RB1LA_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4223_05 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RG_1LE0RF_0LA---_1RG1LA_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4223_06 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RG_1LE1LA_0LF1LA_0LA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LG_1RE1RA_0RF1RA_0RA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4223_07 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RG_1LE1LA_1LF1LA_0LA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LG_1RE1RA_1RF1RA_0RA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4223_08 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RG_1LE1LA_1RD1LA_0LA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LG_1RE1RA_1LD1RA_0RA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4223_09 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RG_1LE1LA_1RE1LA_0LA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LG_1RE1RA_1LE1RA_0RA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4223_10 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RB_1LF1RE_0RD0LC_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD0LB_1RF1LE_0LD0RC_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4223_11 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RD_1LF0RE_1LB0RE_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD0LD_1RF0LE_1RB0LE_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4223_12 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RD_1LF0RE_1LB0RF_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD0LD_1RF0LE_1RB0LF_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4223_13 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RD_1LF1RE_0RD1LC_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD0LD_1RF1LE_0LD1RC_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4223_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0LG---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0RG---_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
