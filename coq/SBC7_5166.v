(* SBC7_5166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5166_00 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RD1LA_1LE0LD_1RF1RG_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RB_0LD1RA_1RE0RD_1LF1LG_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5166_01 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RF0RD_0LE---_1RF0LB_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_5166_02 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LG---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_5166_03 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LG---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_5166_04 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF0LD_1LE0RE_0RB0LB_0RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RB_1LF0RD_1RE0LE_0LB0RB_0LG---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5166_05 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RC1RD_0RE0RA_1RF0LE_0LG---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5166_06 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_5166_07 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RG0RD_1RE0LF_1RF0LE_1LB---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5166_08 : ~halts (TM_from_str "1RB0RC_0LC1LD_0RD0LB_1LA0RE_1LB1RF_1RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RD_0LD0RB_1RA0LE_1RB1LF_1LG0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5166_09 : ~halts (TM_from_str "1RB0RC_0LC1LD_0RF1RD_1LE---_1RF0LB_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5166_10 : ~halts (TM_from_str "1RB0RC_0LC1LD_1RA1RD_1RE0RF_1LB0RA_0LD0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5166_11 : ~halts (TM_from_str "1RB0RC_0LC1LE_0LF0LD_1LE1RG_1RA0LA_0RE1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_0RF0RD_1RE1LG_1LA0RA_0LE1RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5166_12 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LE0LD_1LB---_0RF0RG_0RA1RE_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5166_13 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LE0LD_1LB1RG_0RF0RD_0RA1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_5166_14 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LG1RD_1LB0RF_1RD0LG_---1RA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1RG1LD_1RB0LF_1LD0RG_---1LA_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
