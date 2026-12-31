(* SBC7_10152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10152_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_0RE0LF_1LF0RC_0LA---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1LD_0LE0RF_1RF0LC_0RA---_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10152_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_0RE0LF_1LF0RC_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1LD_0LE0RF_1RF0LC_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10152_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_1LE0LF_1RC0RF_---0RB_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=10 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10152_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LA_1LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RA_1RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1;0] [0;0] [1;0] [0;0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10152_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0RB_1RB0LE_1LF0RA_1LD0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0LB_1LB0RE_1RF0LA_1RD0RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10152_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD1LC_1RB0LB_0RA1RF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD1RC_1LB0RB_0LA1LF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10152_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LE1LD_1LE---_1RF0RG_0RA0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RE1RD_1RE---_1LF0LG_0LA0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10152_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_1LA---_0RF1RE_1RB0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_1RA---_0LF1LE_1LB0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_10152_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_1RE---_0RG0RB_1LA1LB_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_1LE---_0LG0LB_1RA1RB_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10152_09 : ~halts (TM_from_str "1RB1LG_0LC0RF_---0LD_0LE---_1LA1RB_0RG0RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_---0RD_0RE---_1RA1LB_0LG0LE_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10152_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LA0RD_1LE0LB_1RB---_1LC0RC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RA0LD_1RE0RB_1LB---_1RC0LC_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10152_11 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LA1RD_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10152_12 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RB_0LE---_1LA1RB_0RG0RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RD0LB_0RE---_1RA1LB_0LG0LE_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_10152_13 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RB_0LE---_1LA1RB_0RG1RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RD0LB_0RE---_1RA1LB_0LG1LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10152_14 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RB_0RE0RC_1RF---_1LG1RD_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
