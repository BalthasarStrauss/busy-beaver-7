(* SBC7_7214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7214_00 : ~halts (TM_from_str "1RB1LB_0LC0LD_1RF1LA_---1LE_1LC0LB_0LG0RF_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_1LF1RA_---1RE_1RC0RB_0RG0LF_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7214_01 : ~halts (TM_from_str "1RB1LB_0LC0LD_1RF1LA_---1LE_1LC0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_1LF1RA_---1RE_1RC0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_7214_02 : ~halts (TM_from_str "1RB1LB_0LC0LD_1RF1LD_1RE0LA_1RG0RF_0RG---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7214_03 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RD1LC_1LF1RE_0RC1RG_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_0LD1RC_1RF1LE_0LC1LG_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7214_04 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LF0RD_0RE---_0RC1RG_0LA0RF_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7214_05 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LF0RD_1LA0RA_0LA0RF_1RD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1RF0LD_1RA0LA_0RA0LF_1LD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010010 d1a=01 *)
Lemma sbc7_7214_06 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LF0RD_1RE0RG_1RC1LF_0LD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1RF0LD_1LE0LG_1LC1RF_0RD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7214_07 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LF1RD_0LE---_0LA0RF_1RG1LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1RF1LD_0RE---_0RA0LF_1LG1RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7214_08 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LG1LD_1LA---_0RF1RE_0RG1RF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1RG1RD_1RA---_0LF1LE_0LG1LF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7214_09 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RF0RD_1LA---_0RA1LB_0RG0RF_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7214_10 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RF_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7214_11 : ~halts (TM_from_str "1RB1LB_0LC0LF_---1RD_1RE0LE_1LB1RF_0RG1LG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7214_12 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LA0RD_1RE0LB_0LF0LA_0RG1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RA0LD_1LE0RB_0RF0RA_0LG1LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7214_13 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LD0RD_1RE1LG_1LA0RA_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RD0LD_1LE1RG_1RA0LA_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7214_14 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LD0RD_1RE1LG_1LA0RA_0LA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RD0LD_1LE1RG_1RA0LA_0RA0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
