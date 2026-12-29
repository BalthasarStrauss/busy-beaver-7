(* SBC7_400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_00 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LG_1LA1RF_0RG0RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_400_01 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1RD_0LB1LE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RF1LD_0LE0RG_1LC0LB_0RG0RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1LF1RD_0RE0LG_1RC0RB_0LG0LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_400_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1RD_0LE0RE_0RF1LB_0LA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_400_04 : ~halts (TM_from_str "1RB---_0LC1LE_1RF0LD_1LE0RG_1LC0LB_1RD1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_400_05 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0LD_1RA1LB_1RF0RF_0RG1RE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_400_06 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LD_0RE0LF_1LB1RC_0RE0RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_07 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_1LE1LA_0RB0LB_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_1RE1RA_0LB0RB_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_08 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_1LE1LA_0RB0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_1RE1RA_0LB0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_400_09 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0RD_0LE1RG_1LB0RF_0RD0LG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_400_10 : ~halts (TM_from_str "1RB---_0LC1LG_1RE0LD_0RE0RA_1RF1RE_1LG0RD_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_11 : ~halts (TM_from_str "1RB---_0LC1RA_1RF0LD_0RE1RB_1LB0RF_0RG1LF_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_400_12 : ~halts (TM_from_str "1RB---_0LC1RA_1RF0LD_0RE1RB_1LB0RF_1RG1RD_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_400_13 : ~halts (TM_from_str "1RB---_0LC1RB_0LG0LD_0RE0LA_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_400_14 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1RD_1RC0LF_1LD0RG_1LA1LE_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
