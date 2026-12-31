(* SBC7_9682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9682_00 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_0RF0LB_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_0LF0RB_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9682_01 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_0RF0LD_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_0LF0RD_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9682_02 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9682_03 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE1LG_1LC0RC_0LD1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE1RG_1RC0LC_0RD1RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9682_04 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LD1RC_0LA1RE_0RF0LB_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RD1LC_0RA1LE_0LF0RB_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9682_05 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0RB_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9682_06 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0RB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9682_07 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0RB_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9682_08 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RF1RD_0RE1RG_1LF1RC_0LA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9682_09 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LA0RD_1RE0LE_0RB1RB_1LD---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RA0LD_1LE0RE_0LB1LB_1RD---_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9682_10 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD0RC_1RE0LB_---0RF_1LG0RC_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD0LC_1LE0RB_---0LF_1RG0LC_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9682_11 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RE0LD_0RC1LF_1LA1RD_0LD1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1LE0RD_0LC1RF_1RA1LD_0RD1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9682_12 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RE1LD_0LE1RA_0RF0LB_1LB0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1LE1RD_0RE1LA_0LF0RB_1RB0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9682_13 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9682_14 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
