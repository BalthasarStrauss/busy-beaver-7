(* SBC7_3953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3953_00 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LA1RD_1LB0RE_1LC0RG_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RA1LD_1RB0LE_1RC0LG_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3953_01 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LA1RD_1RB0RE_1LC0RD_1LG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RA1LD_1LB0LE_1RC0LD_1RG---_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3953_02 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LA1RD_1RB0RE_1LC0RD_1LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RA1LD_1LB0LE_1RC0LD_1RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3953_03 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LA1RD_1RB0RE_1LC0RD_1LG---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RA1LD_1LB0LE_1RC0LD_1RG---_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3953_04 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RE0LD_1LB1RF_---0RD_1RG0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_1LE0RD_1RB1LF_---0LD_1LG0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3953_05 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RG0LD_1RE1LA_1RF---_1LC0RC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_3953_06 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_1LB1RE_1LA1RB_1LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_1RB1LE_1RA1LB_1RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_07 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF0RG_0RD0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_08 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF1RA_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_09 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_10 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_11 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_3953_12 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RE1RD_1RA0RC_1LA0LB_0LE1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_13 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LA1RB_1LA0RE_1RD1LB_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RA1LB_1RA0LE_1LD1RB_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3953_14 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LA1RB_1LA0RE_1RD1LB_1LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RA1LB_1RA0LE_1LD1RB_1RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
