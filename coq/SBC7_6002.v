(* SBC7_6002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6002_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RB0LD_1LE---_1RF0LF_0LC0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LB0RD_1RE---_1LF0RF_0RC0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6002_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RC1LD_1RA0LF_1LF1RA_0LA1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LC1RD_1LA0RF_1RF1LA_0RA1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6002_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RF0RD_1LF0LE_0LB0RA_1LE1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LF0LD_1RF0RE_0RB0LA_1RE1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6002_03 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6002_04 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0LE0LF_1RF0RD_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0RE0RF_1LF0LD_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6002_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0LE0LF_1RF1RA_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0RE0RF_1LF1LA_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6002_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0LE0LF_1RF1RF_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0RE0RF_1LF1LF_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6002_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0LE0LG_1RF---_1RB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0RE0RG_1LF---_1LB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_6002_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0RD_1RA1LE_0LF1RF_0RB0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0LD_1LA1RE_0RF1LF_0LB0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6002_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LC_0LE0LG_1LF1RA_0RE---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD1RC_0RE0RG_1RF1LA_0LE---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6002_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LC_0LE0LG_1LF1RA_1RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD1RC_0RE0RG_1RF1LA_1LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6002_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_0RE0LB_0LB0RF_1RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RF1RD_0LE0RB_0RB0LF_1LA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6002_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6002_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6002_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_1LE---_0LB1RG_1RG0RE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RF1RD_1RE---_0RB1LG_1LG0LE_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.
