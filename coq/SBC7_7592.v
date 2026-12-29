(* SBC7_7592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7592_00 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1RA1LG_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7592_01 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1RA1RC_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7592_02 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LG_1RE1RF_0LF---_1RA1LF_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=001 *)
Lemma sbc7_7592_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_0LE0RD_1LA0LD_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0RF_0RE0LD_1RA0RD_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7592_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0RF_0LE1LG_1LA0LD_0RD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0LF_0RE1RG_1RA0RD_0LD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_7592_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1LF_1RE1RF_0LA1RD_0RA0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7592_06 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RB_0LE0LA_1LB1LF_0LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1LB_0RE0RA_1RB1RF_0RG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7592_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RE_0LA1LE_1RA0LF_---1LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_7592_08 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RF_0LE0LG_1LA0LD_0RD1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1LF_0RE0RG_1RA0RD_0LD1RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_7592_09 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RG_0LE0RD_1LA0LF_0LE---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1LG_0RE0LD_1RA0RF_0RE---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_7592_10 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RG_0LE0RD_1LA0LF_0LG---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1LG_0RE0LD_1RA0RF_0RG---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7592_11 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1RF_1RE1LF_0LA---_1RG0LA_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7592_12 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1RF_1RE1LF_0LF---_1RG0LA_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7592_13 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1RG_0RE1LG_1LF---_1RA1LB_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7592_14 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD1LD_0RE0LF_1LF1RG_0LA---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD1RD_0LE0RF_1RF1LG_0RA---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
