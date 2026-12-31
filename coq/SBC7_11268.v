(* SBC7_11268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11268_00 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RB_1RE0LG_0RF---_1LC1RA_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11268_01 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RE_1RE1LG_1RF---_1LA0RB_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101101 d1=001101 d1a=- *)
Lemma sbc7_11268_02 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD1RE_1LE---_1RA0LB_1LG0RE_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11268_03 : ~halts (TM_from_str "1RB1RD_0RC0LF_0RD0RG_1LE1RA_0LF1RB_0LA1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11268_04 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0LG_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0RG_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11268_05 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RA_1LE1LG_0RB0LD_1RG1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11268_06 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE0LG_0RF1LC_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE0RG_0LF1RC_0RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_11268_07 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11268_08 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_1RB1LC_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_1LB1RC_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_11268_09 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_1RB1LC_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11268_10 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_1RF1LC_0LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11268_11 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_1RF1LC_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11268_12 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RG_0RF1LC_0LA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LG_0LF1RC_0RA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11268_13 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RA_0LE---_0LB1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11268_14 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RA_0LE---_1LF1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
