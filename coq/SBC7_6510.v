(* SBC7_6510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_6510_00 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RG1LD_1RE0LB_1RA1RD_1LA1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6510_01 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LD1LC_1RE1RA_1RF---_0LC1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6510_02 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LD1LC_1RE1RF_1RF---_0LF1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6510_03 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LE1LD_1LC---_1RF0LA_0RA1LB_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RG_0RE1RD_1RC---_1LF0RA_0LA1RB_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6510_04 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LE1LD_1LC---_1RF0LA_0RA1LB_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RG_0RE1RD_1RC---_1LF0RA_0LA1RB_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6510_05 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RE0LD_1LE---_1RF1LA_1LC0RB_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RG_0LE0RD_1RE---_1LF1RA_1RC0LB_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6510_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LE0RD_1RE0LC_1LF0RB_1LD1LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0RE0LD_1LE0RC_1RF0LB_1RD1RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6510_07 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LE1RD_1RE---_1RC0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6510_08 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LF0RD_0RE1LB_1LB1RF_1RA0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6510_09 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LF0RD_0RE1LB_1LB1RF_1RA0LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_6510_10 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LF0RD_0RE1LB_1LB1RF_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6510_11 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LF1RD_0RE---_1RC0LE_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6510_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RD1RC_1RE0LD_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6510_13 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6510_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
