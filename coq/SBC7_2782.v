(* SBC7_2782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2782_00 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RD1LB_1LE0LC_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LD1RB_1RE0RC_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2782_01 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RD1LD_1LE0LC_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LD1RD_1RE0RC_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2782_02 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RE1LD_1LE1LC_1LA0RA_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LE1RD_1RE1RC_1RA0LA_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2782_03 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RG1LD_1LE1LB_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LG1RD_1RE1RB_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2782_04 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LD0RD_0LG1RE_0LB0LA_0RC---_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1RD0LD_0RG1LE_0RB0RA_0LC---_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2782_05 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RA1LD_1LE1LG_1LF---_0LC0RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LA1RD_1RE1RG_1RF---_0RC0LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2782_06 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RA1LD_1LE1LG_1LF---_0LC0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LA1RD_1RE1RG_1RF---_0RC0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2782_07 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RB1LD_1LE1LB_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LB1RD_1RE1RB_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2782_08 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RD0LB_---0RE_1RA1RG_1LF1RD_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2782_09 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RG1LD_1LE1LB_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LG1RD_1RE1RB_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2782_10 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LE0RA_0LC0RG_1RF1LB_0RB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0RE0LA_0RC0LG_1LF1RB_0LB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2782_11 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LF1RA_0RB0LE_0LF0RF_1RD1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0RF1LA_0LB0RE_0RF0LF_1LD1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2782_12 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LF1RA_0RB0LE_0LF0RG_1RD1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0RF1LA_0LB0RE_0RF0LG_1LD1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2782_13 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LG1RA_0LB1RE_0RF---_1LD0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0RG1LA_0RB1LE_0LF---_1RD0LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2782_14 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RE1RA_---0LB_1LB1RF_1RC0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0LE1LA_---0RB_1RB1LF_1LC0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
