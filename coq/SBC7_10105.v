(* SBC7_10105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10105_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_0RE0LG_1LF1RF_1RB---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10105_01 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RG_0RE0LE_1LA---_1RG1LF_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10105_02 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LA_1RE0LC_1LC1RC_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1RA_1LE0RC_1RC1LC_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10105_03 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LA_1RE1RG_0LA0RF_0LE0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10105_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LA_1RE1RG_0LA0RF_0LE0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10105_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LE_1RE1RG_0LA0RF_0LE0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10105_06 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RC_1LE1RC_0LA0LB_0LG0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LC_1RE1LC_0RA0RB_0RG0LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10105_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RF_1LE0RG_1LC---_0LA0LB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LF_1RE0LG_1RC---_0RA0RB_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10105_08 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RA_---0LE_0LC1LA_0RG0LE_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LA_---0RE_0RC1RA_0LG0RE_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10105_09 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RA_---0LE_0LC1LA_0RG0RE_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LA_---0RE_0RC1RA_0LG0LE_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10105_10 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RA_---0LE_0LC1LA_0RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LA_---0RE_0RC1RA_0LG1LB_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_10105_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB1RE_1LC0LB_0RF1RA_---0LG_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB1LE_1RC0RB_0LF1LA_---0RG_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_10105_12 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RA_1RE0LG_0LA0RE_1LE0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0LA_1LE0RG_0RA0LE_1RE0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10105_13 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD1LC_1RE1RA_1RF0LA_1LE1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10105_14 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RF_0LB1RF_1RA0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
