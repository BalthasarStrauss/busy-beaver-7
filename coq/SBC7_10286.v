(* SBC7_10286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10286_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RD_0LE---_1LF0LE_1RG0LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10286_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RD_0RE1RB_1LA0RB_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10286_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RE_0RE1LG_1LA---_1RG0RB_0LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10286_03 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RE_1LC0LA_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10286_04 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD---_0RE0LF_1LF1RB_1LA0RA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD---_0LE0RF_1RF1LB_1RA0LA_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10286_05 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD---_0RE0LF_1LF1RB_1LA0RA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD---_0LE0RF_1RF1LB_1RA0LA_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10286_06 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0RB_1RE1RA_1RF0LA_0LE---_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10286_07 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0RF_0LE---_1RF0LG_0LE0RA_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10286_08 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0RA_1LE---_1LF0LD_1RB0LC_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD0LA_1RE---_1RF0RD_1LB0RC_1LG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10286_09 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0RE_1RE0RA_0LC1RF_0RE1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10286_10 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0RF_0LE---_0RB1LF_0LA1RB_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD0LF_0RE---_0LB1RF_0RA1LB_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10286_11 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_10286_12 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RB_1RE0LF_0LB1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD1LB_1LE0RF_0RB1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;1;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10286_13 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RB_1RE0LF_0LC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD1LB_1LE0RF_0RC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10286_14 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RB_1RE0LF_0RB1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD1LB_1LE0RF_0LB1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
