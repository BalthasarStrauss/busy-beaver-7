(* SBC7_5981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5981_00 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LF0RD_---0LE_0LC1RG_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RF0LD_---0RE_0RC1LG_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_5981_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LF1RD_---0RE_0RB1RB_0LG0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RF1LD_---0LE_0LB1LB_0RG0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5981_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RC0LD_1LE0LB_1RA0RF_1RG0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5981_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1LE0LB_1RA0RF_1RG0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5981_04 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA0LG_---1RC_0LD0RA_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5981_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA0LG_---1RC_0LD0RA_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5981_06 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA0LG_---1RC_0LD0RA_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5981_07 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LA0LD_1LE0LB_1RA0RF_1RG0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_5981_08 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD0LC_1RA0LB_1RF0RD_0RG0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD0RC_1LA0RB_1LF0LD_0LG0RG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5981_09 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD0LC_1RA0LB_1RF0RD_1RG1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD0RC_1LA0RB_1LF0LD_1LG1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5981_10 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD0RD_0LF0RE_0RC0LD_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD0LD_0RF0LE_0LC0RD_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5981_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1LA0LG_1RD1RF_0RG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1RA0RG_1LD1LF_0LG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5981_12 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1LA0LG_1RD1RF_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1RA0RG_1LD1LF_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5981_13 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1LA0LG_1RD1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1RA0RG_1LD1LF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_5981_14 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1RC0LG_1RD1RF_0RA0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1LC0RG_1LD1LF_0LA0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
