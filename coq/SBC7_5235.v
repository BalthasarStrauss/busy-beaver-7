(* SBC7_5235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_5235_00 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LD0LE_0LC0LF_1RC0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5235_01 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE---_1LA0LF_1LB0LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5235_02 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LA_1RA0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5235_03 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LA_1RB0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_5235_04 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LE_1RB0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_5235_05 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE1RD_0LC0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5235_06 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE1RD_1RA0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5235_07 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_0LE0RF_1RF1RB_0RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5235_08 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LB_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RB_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5235_09 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LG_1LC1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RG_1RC1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5235_10 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RF_1RE1LG_0RA---_0LA0LB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LF_1LE1RG_0LA---_0RA0RB_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5235_11 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RF_1RE1LG_0RA---_0RA0LB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LF_1LE1RG_0LA---_0LA0RB_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5235_12 : ~halts (TM_from_str "1RB0RC_1LB0LC_1LD0LE_1LE0RE_0LF0RG_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1RD0RE_1RE0LE_0RF0LG_1LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5235_13 : ~halts (TM_from_str "1RB0RC_1LB0LC_1LD1RE_0LE1LF_0RA0LG_0LD1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1RD1LE_0RE1RF_0LA0RG_0RD1RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010010 d1=110110 d1a=1101 *)
Lemma sbc7_5235_14 : ~halts (TM_from_str "1RB0RC_1LB0LC_1LD1RE_0LE1LF_0RA1LG_0LD1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1RD1LE_0RE1RF_0LA1RG_0RD1RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
