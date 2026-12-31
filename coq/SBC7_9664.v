(* SBC7_9664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9664_00 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9664_01 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9664_02 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9664_03 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9664_04 : ~halts (TM_from_str "1RB1LF_0LC---_0LG1LD_1LE0RF_0RD1RB_1LC1RE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RG1RD_1RE0LF_0LD1LB_1RC1LE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9664_05 : ~halts (TM_from_str "1RB1LF_0LC---_0LG1RD_0RE0LB_1LF1RG_0LA0RD_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9664_06 : ~halts (TM_from_str "1RB1LF_0LC---_0LG1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9664_07 : ~halts (TM_from_str "1RB1LF_0LC---_0LG1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9664_08 : ~halts (TM_from_str "1RB1LF_0LC---_0RA1RD_0RE0LE_1LC1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9664_09 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1LC_1RA1RE_1RF0LA_0LG1RC_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9664_10 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1LD_1RE0LA_1RF1RD_1LD0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9664_11 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1LD_1RE0LA_1RF1RD_1LD0RG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9664_12 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RF_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9664_13 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9664_14 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
