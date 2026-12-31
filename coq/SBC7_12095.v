(* SBC7_12095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12095_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD1LC_0RA1LE_1RB0LC_0RG0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12095_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_0LB1RF_0RA0RE_---0RG_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12095_02 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_0LB1RF_0RA0RE_---0RG_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12095_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_0LB1RF_0RA0RE_---0RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12095_04 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_1LE1LF_0RD0RG_1LG0LE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_1RE1RF_0LD0LG_1RG0RE_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12095_05 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_1LE1LF_1RF1LF_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_1RE1RF_1LF1RF_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12095_06 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_1LE1LF_1RF1LG_0RG0RA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_1RE1RF_1LF1RG_0LG0LA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12095_07 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_1LE1LF_1RF1RC_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_1RE1RF_1LF1LC_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12095_08 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LA0LD_1LE1LC_1RE1RA_0RG---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12095_09 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LD1LC_1RE1LC_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12095_10 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LD1LC_1RE1RG_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12095_11 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_0LC0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12095_12 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LG0RD_0RA1RE_0LF---_0RC0LB_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12095_13 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_1LE0LG_1RA1LG_1RB---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12095_14 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_1LE0LG_1RA1RC_1RB---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
