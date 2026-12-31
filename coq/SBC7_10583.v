(* SBC7_10583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10583_00 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RG_0LA0LE_1RG0RF_0LC---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10583_01 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10583_02 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10583_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10583_04 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10583_05 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RA_0RA0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0LA_0LA0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10583_06 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RA_1RB0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0LA_1LB0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10583_07 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RA_1RC0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0LA_1LC0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_10583_08 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RE_1LB0LE_1LF0LC_1LG---_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_10583_09 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_10583_10 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0RA_1LE1LG_1LF---_1RB0LD_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=11 *)
Lemma sbc7_10583_11 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RF_0LA0LE_0LF1LD_1LA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_10583_12 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RF_0LA0LE_0LF1LD_1LA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=11 *)
Lemma sbc7_10583_13 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RF_0LA0LE_0LF1RE_1LA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10583_14 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_0LF0LE_1LC0LD_0RB---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_0RF0RE_1RC0RD_0LB---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.
