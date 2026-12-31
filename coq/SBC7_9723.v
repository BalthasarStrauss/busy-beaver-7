(* SBC7_9723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9723_00 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9723_01 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE1LG_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9723_02 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RD1RC_1LE0RE_0LA0RA_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_0LD1LC_1RE0LE_0RA0LA_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9723_03 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RG0LD_0LE---_1RF1LB_0RB1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_0LG0RD_0RE---_1LF1RB_0LB1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9723_04 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LE1RD_0RC0LE_0LA0RA_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1RE1LD_0LC0RE_0RA0LA_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9723_05 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9723_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_9723_07 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0LD_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0RD_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_9723_08 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0LD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0RD_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_9723_09 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0RB_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0LB_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_9723_10 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE1RG_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE1LG_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9723_11 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA1RD_0RE0LB_1LC0RC_1LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA1LD_0LE0RB_1RC0LC_1RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_9723_12 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9723_13 : ~halts (TM_from_str "1RB1LF_0LC1RG_0RA1LD_0RE0RB_0LF1LE_1LB---_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9723_14 : ~halts (TM_from_str "1RB1LF_0LC1RG_0RE1RD_0RB0LB_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
