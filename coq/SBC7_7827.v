(* SBC7_7827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_7827_00 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_0LE0LA_1RA0LF_1LG---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_7827_01 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_0LE0LA_1RA0LF_1LG---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7827_02 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_---0LE_0LF1RA_0LA0RG_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7827_03 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_1LG0LE_0LF1RA_0LA0RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7827_04 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LA1LB_0LD1RE_0RG0RF_0RB---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7827_05 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LA1LB_1LC1RE_0RF0LA_1LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_7827_06 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD0RG_1RA0LE_1LF1RE_1LB0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7827_07 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD0RG_1RA0LE_1LF1RE_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7827_08 : ~halts (TM_from_str "1RB1LC_1RC0RD_0RD0RG_1LE1RB_0LF0LF_1RA1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7827_09 : ~halts (TM_from_str "1RB1LC_1RC0RD_0RD0RG_1LE1RB_0LF0LF_1RF1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7827_10 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RC1RE_---0RF_1RD0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7827_11 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE1RF_0RA0RC_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7827_12 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7827_13 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7827_14 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RB_0LA0LE_1LF1RD_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LB_0RA0RE_1RF1LD_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
