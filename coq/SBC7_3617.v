(* SBC7_3617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3617_00 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1LD_0RE---_0RA1LF_0LE1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1RD_0LE---_0LA1RF_0RE1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3617_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1RD_---1LE_0RA1LF_0LE1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1LD_---1RE_0LA1RF_0RE1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_3617_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_---1RD_1RA1LE_1LC0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3617_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_0RG0RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3617_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LG_0RG0RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3617_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_1LA0LC_1LD1LG_0LF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1LD_1RA0RC_1RD1RG_0RF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3617_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_1LA0LC_1LD1LG_0LF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1LD_1RA0RC_1RD1RG_0RF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3617_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3617_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3617_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3617_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3617_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_3617_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD1RC_0LF0LA_0RB0RG_1RG1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3617_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD1RD_0LF0LA_0RB0RG_1RG1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3617_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD1RD_0RF1RE_1LA0LC_1RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
