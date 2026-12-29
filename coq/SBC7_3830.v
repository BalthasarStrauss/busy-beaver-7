(* SBC7_3830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_00 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD1RG_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_01 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LE0RD_1LC0LD_1RA1LC_---0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_02 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LE1RD_1LD0LE_1RA1LC_---0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3830_03 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD1RC_1LE0RA_1RB0LG_0LB0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0LD1LC_1RE0LA_1LB0RG_0RB0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3830_04 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD1RC_1LE0RA_1RB0LG_0LB0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0LD1LC_1RE0LA_1LB0RG_0RB0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3830_05 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD1RC_1LE1RA_0LA---_0RB0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3830_06 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD1RD_1RE1LG_1LA0RA_1LA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_07 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RA0LD_0RE1RD_1LB---_0RE0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_08 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RA0LD_0RE1RF_1LB---_0RE0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3830_09 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RA0RD_1RE0LG_1LA1RB_1LD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0LA0LD_1LE0RG_1RA1LB_1RD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3830_10 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RD1RD_1RE---_1LA0RA_1LA0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3830_11 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RE0RD_1RE---_1RF0RB_1LB1RC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3830_12 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_1RC1LE_0RF---_1LB1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RD0LD_1LC1RE_0LF---_1RB1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3830_13 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_1RE---_1LF0RD_1LB1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RD0LD_1LE---_1RF0LD_1RB1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3830_14 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_1RE---_1LF1RB_1LB1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RD0LD_1LE---_1RF1LB_1RB1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
