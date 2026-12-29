(* SBC7_142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_142_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1RC_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_142_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1LE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1RE_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_142_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_0LF0RG_1LA0RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_0RF0LG_1RA0LC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_142_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LG1LD_0RE---_0RA0LF_1LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RG1RD_0LE---_0LA0RF_1RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_142_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_142_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_142_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0LD_1LE0RC_1LC1LB_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF0RD_1RE0LC_1RC1RB_0LA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_142_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF1LD_0LE0LA_1LF0RC_1LA1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF1RD_0RE0RA_1RF0LC_1RA1LE_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_142_08 : ~halts (TM_from_str "1RB0LB_0LC1LA_0LF1LD_0RE0LG_1LC1RD_1RD1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_0RF1RD_0LE0RG_1RC1LD_1LD1RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_142_09 : ~halts (TM_from_str "1RB0LB_0LC1LA_1LF0RD_0RE0RF_1LB1RE_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_1RF0LD_0LE0LF_1RB1LE_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_142_10 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LA1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_142_11 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LC1LD_0LE0LA_1LF0RE_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RC1RD_0RE0RA_1RF0LE_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_142_12 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_142_13 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LE1LF_1LB0RG_0RE---_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RE1RF_1RB0LG_0LE---_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_142_14 : ~halts (TM_from_str "1RB0LB_0LC1RB_0LA1RD_1RE---_1LF0RG_1LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.
