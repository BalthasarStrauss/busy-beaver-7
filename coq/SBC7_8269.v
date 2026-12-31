(* SBC7_8269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_8269_00 : ~halts (TM_from_str "1RB1LD_1LC1LC_0LF0RD_0RC1RE_1RD1RG_0LA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8269_01 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LA1RD_0LF0RE_1LC1RB_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RA1LD_0RF0LE_1RC1LB_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8269_02 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LB_0LE0RF_1RA0LF_1RG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RB_0RE0LF_1LA0RF_1LG1LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8269_03 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8269_04 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8269_05 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8269_06 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8269_07 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LE0RA_0LE0RF_1RA0LA_---1RG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8269_08 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LF0RD_---0RE_1LC1RA_0LG0LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RF0LD_---0LE_1RC1LA_0RG0RC_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8269_09 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LF1RD_1LF0RE_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RF1LD_1RF0LE_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8269_10 : ~halts (TM_from_str "1RB1LD_1LC1LD_0RF0RD_1LC1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0LF0LD_1RC1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8269_11 : ~halts (TM_from_str "1RB1LD_1LC1LD_0RF0RD_1LC1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0LF0LD_1RC1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8269_12 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE1LA_1LG0RE_1RB0RF_---1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_1RE1RA_1RG0LE_1LB0LF_---1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8269_13 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE1RD_0LG0RE_1LF1RB_0LA---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_1RE1LD_0RG0LE_1RF1LB_0RA---_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8269_14 : ~halts (TM_from_str "1RB1LD_1LC1LD_1RA0LB_0RC0RE_1RF1LF_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
