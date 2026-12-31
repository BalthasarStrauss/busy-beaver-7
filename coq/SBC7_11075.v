(* SBC7_11075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11075_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE0RB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE0LB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11075_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE1LE_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE1RE_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11075_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11075_03 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE1LE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE1RE_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11075_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE1LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE1RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11075_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_0LE1RD_1LE0RA_1LF0LE_1LB1LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0RE1LD_1RE0LA_1RF0RE_1RB1RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11075_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_0LE1RD_1LE0RA_1LF1LE_1LB1LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0RE1LD_1RE0LA_1RF1RE_1RB1RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11075_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_0RD0LE_1RF0LB_1RF1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100111 d1a=1001 *)
Lemma sbc7_11075_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_0RF0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;1;1] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001111 d1a=001 *)
Lemma sbc7_11075_09 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_0RF0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11075_10 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_1RF0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11075_11 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_1RF1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11075_12 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_1RF1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11075_13 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RD_1LA0LE_1RF0LB_1RF1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11075_14 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA1LB_0LC1LE_1RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0LA1RB_0RC1RE_1LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
