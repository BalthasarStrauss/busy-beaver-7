(* SBC7_1773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1773_00 : ~halts (TM_from_str "1RB0LC_0LA1LE_0LD1RF_1RE1LB_1RF---_1LD0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_0RD1LF_1LE1RB_1LF---_1RD0LG_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1773_01 : ~halts (TM_from_str "1RB0LC_0LA1LE_0LD1RG_1RE1LF_0RF---_1LC0RC_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1773_02 : ~halts (TM_from_str "1RB0LC_0LA1LE_0RD---_1RE0LG_1RF0RE_1LD0RA_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1773_03 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RA_1LA0LB_---1RF_1LG0RF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LA_1RA0RB_---1LF_1RG0LF_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1773_04 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RA_1LA0LB_---1RF_1RG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LA_1RA0RB_---1LF_1LG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1773_05 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RF_1LA0LB_---1RC_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LF_1RA0RB_---1LC_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1773_06 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RF_1LA0LB_---1RC_1RG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LF_1RA0RB_---1LC_1LG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1773_07 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RF_1LA0LB_---1RF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LF_1RA0RB_---1LF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1773_08 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RF_1LA0LB_---1RF_1RG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LF_1RA0RB_---1LF_1LG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1773_09 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0RG_1LA0LB_---1RF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD0LG_1RA0RB_---1LF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1773_10 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LA_1RA0RE_0RG1LF_1RG---_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1773_11 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LA_1RA0RG_1RF1LE_1RD1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1773_12 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LB_1LE0LB_1RF1RG_1LA0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RB_1RE0RB_1LF1LG_1RA0LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1773_13 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LD_1LA0LB_---1RF_1LG0RF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RD_1RA0RB_---1LF_1RG0LF_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1773_14 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LD_1LA0LB_---1RF_1RG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RD_1RA0RB_---1LF_1LG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
