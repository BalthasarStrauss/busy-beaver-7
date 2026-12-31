(* SBC7_15449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15449_00 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_0RD1LE_0LA---_0LG1RF_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_0LD1RE_0RA---_0RG1LF_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15449_01 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_0RD1LE_0LA---_0LG1RF_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_0LD1RE_0RA---_0RG1LF_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15449_02 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_0RE0LF_1LA1LF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_0LE0RF_1RA1RF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15449_03 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_0RE0LG_1LA1LF_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_0LE0RG_1RA1RF_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15449_04 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0RE0LF_1LA1LF_0LA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0LE0RF_1RA1RF_0RA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15449_05 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1LE_0LA0LB_0RF1LB_---0RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD1RE_0RA0RB_0LF1RB_---0LG_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15449_06 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD0RB_1LE1RF_0LA0LE_0RG0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15449_07 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD0RB_1LE1RF_0LA0LE_1LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC1RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LG0LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15449_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15449_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LG1RB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
