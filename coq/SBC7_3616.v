(* SBC7_3616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3616_00 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA1LD_0LE1LF_0RA1LD_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA1RD_0RE1RF_0LA1RD_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3616_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RB0LD_1LE0LA_1LC0RF_0RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LB0RD_1RE0RA_1RC0LF_0LA1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3616_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC0RF_1LD0RG_1RB0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC0LF_1RD0LG_1LB0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3616_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC1LF_1LD1LD_---1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC1RF_1RD1RD_---1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3616_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC1RF_1LD1LD_---1LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC1LF_1RD1RD_---1RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3616_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1LD_1LC0LF_1RE0RA_0LA0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA1RD_1RC0RF_1LE0LA_0RA0RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3616_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1RD_0RG1RC_0LG0RF_0LC---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3616_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1RD_0RG1RC_0LG0RF_0LC---_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3616_08 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1LA0LB_1LD0RF_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1RA0RB_1RD0LF_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3616_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1LA0LB_1LD0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1RA0RB_1RD0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3616_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1LA1LG_0RA0RF_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1RA1RG_0LA0LF_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3616_11 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1LA1LG_0RA0RF_1RB1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1RA1RG_0LA0LF_1LB1RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3616_12 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1LD_0LC1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1RD_0RC1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3616_13 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1LD_0LE---_0RA1LF_0LE1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1RD_0RE---_0LA1RF_0RE1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3616_14 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1LD_0LE---_0RA1LF_0RC1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1RD_0RE---_0LA1RF_0LC1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
