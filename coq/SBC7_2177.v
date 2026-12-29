(* SBC7_2177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_2177_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LF_0RE1LF_1RC---_1LA0LB_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1RF_0LE1RF_1LC---_1RA0RB_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2177_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1RF_1LE0LB_0RF---_1LD0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1LF_1RE0RB_0LF---_1RD0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2177_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1RF_1LE0LB_0RF---_1LD0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1LF_1RE0RB_0LF---_1RD0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2177_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE1RD_1RD1LF_1LB0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE1LD_1LD1RF_1RB0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2177_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE1RD_1RD1LF_1LB0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE1LD_1LD1RF_1RB0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2177_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LE_1LE0RB_0LF---_1RC0LC_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2177_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RG_1LE1RA_1LF---_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LG_1RE1LA_1RF---_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_2177_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD1LE_1RA---_0LF0LC_1LB0LB_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD1RE_1LA---_0RF0RC_1RB0RB_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2177_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD---_1LE0LF_1RF1LB_0LA1LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD---_1RE0RF_1LF1RB_0RA1RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2177_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD---_1LE1RD_1RD1LF_1LB0LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD---_1RE1LD_1LD1RF_1RB0RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2177_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD---_1LE1RD_1RD1LF_1LB0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD---_1RE1LD_1LD1RF_1RB0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2177_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD---_1RE1LE_1LF0LD_1LB1LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD---_1LE1RE_1RF0RD_1RB1RC_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2177_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LB_1RE1LD_0RB1RF_0RA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2177_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LB_1RE1LD_1RB1RF_0RA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_2177_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LB_1RE1RF_0RA0LD_1RG0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
