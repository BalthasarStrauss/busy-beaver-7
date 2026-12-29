(* SBC7_599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_599_00 : ~halts (TM_from_str "1RB---_1LC0LE_0RB0RD_0RA1RE_1LF1RD_1RC0LG_0LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_599_01 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_1RE1LD_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_599_02 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LC_0LE0RA_1LF1RG_1RD1LG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_599_03 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0RD_1RF1RE_1LF0RA_0LG0LF_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LD0LD_1LF1LE_1RF0LA_0RG0RF_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_599_04 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LD_0RB0RG_1LF1RD_1RG0LE_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_599_05 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1RA0LG_1RC0RE_0LD0RA_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_599_06 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1RA0LG_1RC0RE_0LD0RA_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_599_07 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_0LE1LA_0LB0RF_1RG1LF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_0RE1RA_0RB0LF_1LG1RF_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_599_08 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_0LE1LA_0LB0RF_1RG1LF_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_0RE1RA_0RB0LF_1LG1RF_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_599_09 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1LE1LG_0LC1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_1RE1RG_0RC1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_599_10 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1LE1LG_1LA1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_1RE1RG_1RA1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_599_11 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1LE1LG_1LB1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_1RE1RG_1RB1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_599_12 : ~halts (TM_from_str "1RB---_1LC0LE_0RG0LD_1RA1LE_0LB1RF_0RC0LB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_599_13 : ~halts (TM_from_str "1RB---_1LC0LE_0RG1LD_1LE1LF_0RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LG1RD_1RE1RF_0LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_599_14 : ~halts (TM_from_str "1RB---_1LC0LE_0RG1LD_1LE1LF_0RE1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LG1RD_1RE1RF_0LE1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
