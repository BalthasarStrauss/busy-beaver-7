(* SBC7_12216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12216_00 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0LD_1LE1LE_1LC0LB_1LC0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0RD_1RE1RE_1RC0RB_1RC0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12216_01 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0LD_1LE1LF_0RD0LB_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0RD_1RE1RF_0LD0RB_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12216_02 : ~halts (TM_from_str "1RB1RG_0LC0RD_---1RD_1RE1LF_0LD0LG_1RA0LE_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12216_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LE1LD_1LE1RF_1LA0RG_0RD1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RE1RD_1RE1LF_1RA0LG_0LD1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12216_04 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LF0RD_1RE1LB_1LB0RA_1LD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RF0LD_1LE1RB_1RB0LA_1RD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12216_05 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LF0RD_1RE1LB_1LC0RA_1LD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RF0LD_1LE1RB_1RC0LA_1RD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12216_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LF0RD_1RE1LB_1LF0RA_1LD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RF0LD_1LE1RB_1RF0LA_1RD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12216_07 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LG1LA_1LE1RC_1LF0LE_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RG1RA_1RE1LC_1RF0RE_0LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12216_08 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LG1LA_1LE1RC_1LF0LE_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RG1RA_1RE1LC_1RF0RE_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_12216_09 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LG1LD_1LE---_1RF0LC_1LG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_12216_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LG1LD_1LE---_1RF0LC_1RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_12216_11 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RE0LD_1RA1RE_1RF---_1LG0LB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12216_12 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LC_1LE1RE_0RF0RB_1RA1RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12216_13 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LD1LC_1RE0LB_0RG0RF_0RD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_1RD1RC_1LE0RB_0LG0LF_0LD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12216_14 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
