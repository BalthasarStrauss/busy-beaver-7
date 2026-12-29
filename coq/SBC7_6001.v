(* SBC7_6001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6001_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RC1LD_1LE1LA_0LB0LD_0LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LC1RD_1RE1RA_0RB0RD_0RG1LF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_6001_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RD0LB_1RA0RD_1RF---_1LG0RB_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6001_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RF0LD_0LE1RG_1RF0LA_0RA0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6001_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RF1LD_1LE0RC_0LB0LG_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LF1RD_1RE0LC_0RB0RG_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6001_04 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RF1LD_1LE1LE_0LB0LG_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LF1RD_1RE1RE_0RB0RG_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6001_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RF1LD_1RC1LE_0LB0LG_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LF1RD_1LC1RE_0RB0RG_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6001_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_---1LD_1RA0LF_1LF1RA_0LA1RA_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_---1RD_1LA0RF_1RF1LA_0RA1LA_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6001_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LC0RD_1RA0LE_1LF1RC_0RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RC0LD_1LA0RE_1RF1LC_0LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6001_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LC0RD_1RA0LE_1LF1RC_1LD0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RC0LD_1LA0RE_1RF1LC_1RD0LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6001_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE0RD_0LC0LD_1RF1LB_0RB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RE0LD_0RC0RD_1LF1RB_0LB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6001_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE1LD_0LC0RG_1RE1RF_0RA0RD_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6001_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE1RD_0LD0LC_1RF1LB_0RB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RE1LD_0RD0RC_1LF1RB_0LB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6001_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE1RD_0LE0LD_1RF1LB_0RB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RE1LD_0RE0RD_1LF1RB_0LB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6001_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LG1LD_0RA---_0RB0LF_0LC0RG_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RG1RD_0LA---_0LB0RF_0RC0LG_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6001_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_1RA0LF_1LF1RA_0LA1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA1RD_1LA0RF_1RF1LA_0RA1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
