(* SBC7_7721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7721_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_1LB---_1RG0RC_1LA1LE_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_1RB---_1LG0LC_1RA1RE_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7721_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_1LB0LC_0RF1RE_1LG1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_1RB0RC_0LF1LE_1RG1RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7721_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_1LB0LC_0RF1RE_1LF1LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_1RB0RC_0LF1LE_1RF1RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7721_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_1RB0LE_1LC1RF_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_1LB0RE_1RC1LF_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7721_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_1RB0LE_1LC1RF_0LF0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_1LB0RE_1RC1LF_0RF0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_7721_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RE_1RE0LG_0RF0LE_1RC0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LE_1LE0RG_0LF0RE_1LC0RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7721_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0RD1LB_1RG0RC_---0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_7721_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1LA0LG_1RG0RF_---1RB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_1RA0RG_1LG0LF_---1LB_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_7721_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1LA0LG_1RG0RF_---1RB_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_1RA0RG_1LG0LF_---1LB_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7721_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1LA1LB_1RG0RC_---0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7721_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1LA1LB_1RG0RC_---0LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7721_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1RE1LD_0RC1RB_0LG0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_7721_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_1LE1LB_1RF0RC_1RA1RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_7721_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LA_0RC0LF_---1RF_1RG0LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RA_0LC0RF_---1LF_1LG0RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_7721_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LA_1RB0LF_---1RF_1RG0LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RA_1LB0RF_---1LF_1LG0RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
