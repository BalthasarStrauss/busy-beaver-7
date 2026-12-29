(* SBC7_4673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4673_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1LF_0LE1LG_1LF0LF_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1RF_0RE1RG_1RF0RF_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4673_01 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD---_1RE1LF_1LD0RA_0LB0LE_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4673_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LB_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4673_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LC_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_4673_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LC_1LE1LA_0RF0LD_1LC0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1LD0RC_1RE1RA_0LF0RD_1RC0RF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_4673_05 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LC_1LE1LA_1RF0LD_---0LG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1LD0RC_1RE1RA_1LF0RD_---0RG_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4673_06 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LE_0LC---_1LF0LG_1RA0LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4673_07 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LF_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4673_08 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LF_0RE1LD_0LF1LA_1LC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4673_09 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LF_0RE1LD_1LB1LA_1LC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4673_10 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD1LE_0LC---_1LF1RE_1RA0LE_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4673_11 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD1RD_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4673_12 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA0LF_1LD0LG_1LC1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA0RF_1RD0RG_1RC1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4673_13 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA0LF_1LD1RG_1LE1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA0RF_1RD1LG_1RE1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4673_14 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RA0LF_0RA0LB_1LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LA0RF_0LA0RB_1RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
