(* SBC7_7859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7859_00 : ~halts (TM_from_str "1RB1LD_0LC0LD_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7859_01 : ~halts (TM_from_str "1RB1LD_0LC0LE_0LA1RD_0LE---_1LF0RF_1RG1LB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0RA1LD_0RE---_1RF0LF_1LG1RB_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7859_02 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1LC_1LF1RE_0RC1LB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_03 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE0RF_0LA1RG_0LA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE0LF_0RA1LG_0RA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_04 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE0RF_0LA1RG_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE0LF_0RA1LG_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_05 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE0RF_0LA1RG_0LA1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE0LF_0RA1LG_0RA1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_06 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE0RF_0LA1RG_0LA1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE0LF_0RA1LG_0RA1LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7859_07 : ~halts (TM_from_str "1RB1LD_0LC0LE_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7859_08 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1LB_0LE0RF_1RF---_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7859_09 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE0RE_0LA1RB_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE0LE_0RA1LB_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7859_10 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE0RE_0LA1RB_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE0LE_0RA1LB_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7859_11 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE1RB_0LA0RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE1LB_0RA0LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_12 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE1RB_0LA0RG_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE1LB_0RA0LG_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7859_13 : ~halts (TM_from_str "1RB1LD_0LC0LF_1LE0RD_1RC1RD_0RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1RE0LD_1LC1LD_0LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7859_14 : ~halts (TM_from_str "1RB1LD_0LC0LF_1RD1LB_0RE0RD_1RA1RE_0LG1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
