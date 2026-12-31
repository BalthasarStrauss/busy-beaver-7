(* SBC7_9676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9676_00 : ~halts (TM_from_str "1RB1LF_0LC0LB_0RE1RD_0RC---_1LF1RA_0LG0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9676_01 : ~halts (TM_from_str "1RB1LF_0LC0LB_0RF1RD_0RE---_1LF1RC_0LA0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9676_02 : ~halts (TM_from_str "1RB1LF_0LC0LB_0RF1RD_0RE1LG_1LF1RC_0LA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9676_03 : ~halts (TM_from_str "1RB1LF_0LC0LB_0RG1RD_0RE---_1LF1RC_0LA1RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9676_04 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RG1LD_1LE0RF_0RA0LE_0LC1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_1LG1RD_1RE0LF_0LA0RE_0RC1LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9676_05 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RG1RD_0RE---_0RF1LA_1LB0RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_1LG1LD_0LE---_0LF1RA_1RB0LC_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9676_06 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RG1RD_0RE0LA_0RF1LA_1LB0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_1LG1LD_0LE0RA_0LF1RA_1RB0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9676_07 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9676_08 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9676_09 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9676_10 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9676_11 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0LB_1LC0RC_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0RB_1RC0LC_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9676_12 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9676_13 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0RB_1LC0RC_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0LB_1RC0LC_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9676_14 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0RB_1LC0RC_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0LB_1RC0LC_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
