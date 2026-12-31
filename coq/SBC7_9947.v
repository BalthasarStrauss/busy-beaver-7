(* SBC7_9947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_00 : ~halts (TM_from_str "1RB1LF_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_01 : ~halts (TM_from_str "1RB1LF_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_02 : ~halts (TM_from_str "1RB1LF_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9947_03 : ~halts (TM_from_str "1RB1LF_1LC---_0RE0RD_1RA1RE_1RF0LA_1LG0RC_1LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9947_04 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_1RC1LE_1RA1RF_0RG0LD_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9947_05 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_1RF0RC_0LD1LG_1LE1LF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_1LF0LC_0RD1RG_1RE1RF_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9947_06 : ~halts (TM_from_str "1RB1LF_1LC---_0RG0RD_1RE0LD_0LA1LC_1RG1LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9947_07 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1RD_0LA0RE_1LC1RE_1LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RA1LD_0RA0LE_1RC1LE_1RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9947_08 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1RD_0LF0RE_0RF1RD_1RG0LB_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_09 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1RD_0RG0RE_1RF0RD_0LA0LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9947_10 : ~halts (TM_from_str "1RB1LF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RF1RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LF1LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_11 : ~halts (TM_from_str "1RB1LF_1LC---_1LF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_12 : ~halts (TM_from_str "1RB1LF_1LC---_1LF1RD_0RG0RE_1RF0RD_0LA0LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9947_13 : ~halts (TM_from_str "1RB1LF_1LC---_1LG1RD_1LE0LD_0RA0LB_1RG0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RG1LD_1RE0RD_0LA0RB_1LG0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9947_14 : ~halts (TM_from_str "1RB1LF_1LC---_1RA0LD_0LE0RC_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1LA0RD_0RE0LC_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
