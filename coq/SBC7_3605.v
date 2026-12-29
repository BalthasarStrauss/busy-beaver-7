(* SBC7_3605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3605_00 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RC1LD_1LE---_1RF0LG_0LG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0LC1RD_1RE---_1LF0RG_0RG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3605_01 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LE0LD_0RB---_1RF0LG_0LG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_1RE0RD_0LB---_1LF0RG_0RG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3605_02 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LE1LD_1LE---_1RF0LG_0LG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_1RE1RD_1RE---_1LF0RG_0RG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3605_03 : ~halts (TM_from_str "1RB0LE_1LC1LC_0RE0LD_1RE0LA_0RF0LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3605_04 : ~halts (TM_from_str "1RB0LE_1LC1LC_0RG0LD_1RE0LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3605_05 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD1LC_0LE0LB_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD1RC_0RE0RB_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3605_06 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD1LC_0LE0LB_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD1RC_0RE0RB_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3605_07 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LE0RD_0LF0RC_1LD1RG_1RA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RC_1RE0LD_0RF0LC_1RD1LG_1LA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3605_08 : ~halts (TM_from_str "1RB0LE_1LC1LC_1RD0LB_1LA0RE_1RF0LD_1RD1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3605_09 : ~halts (TM_from_str "1RB0LE_1LC1LD_---0RD_0RG1LE_0LF0RB_1RD1LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_---0LD_0LG1RE_0RF0LB_1LD1RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3605_10 : ~halts (TM_from_str "1RB0LE_1LC1LD_0LF1RD_0RG0LA_0LF---_1RD1LB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0RF1LD_0LG0RA_0RF---_1LD1RB_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3605_11 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RB0LD_1LA1RE_0LC0RF_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0LB0RD_1RA1LE_0RC0LF_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3605_12 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RB0LD_1LA1RE_0LC0RF_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0LB0RD_1RA1LE_0RC0LF_1LB0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3605_13 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RB0LD_1LA1RE_0LC0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0LB0RD_1RA1LE_0RC0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3605_14 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RD0RD_1LF1RE_0RC1LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_0LD0LD_1RF1LE_0LC1RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
