(* SBC7_177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_177_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LF0RC_0RG0LE_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RF0LC_0LG0RE_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_177_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RF_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_177_02 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_177_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LG_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RG_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_177_04 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RG_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_177_05 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0RG_0RG1LG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0LG_0LG1RG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_177_06 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RF_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_177_07 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LB_0RE1RD_1LF0RG_1RC0LA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RD1RB_0LE1LD_1RF0LG_1LC0RA_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_177_08 : ~halts (TM_from_str "1RB---_0LC0LF_0LF0RD_0RE1LA_1LC1RG_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_177_09 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE1LB_1RF0RD_1LD0LB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE1RB_1LF0LD_1RD0RB_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_177_10 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE1LB_1RF0RD_1LD0LF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE1RB_1LF0LD_1RD0RF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_177_11 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE1LB_1RF0RD_1LD0LF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE1RB_1LF0LD_1RD0RF_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_177_12 : ~halts (TM_from_str "1RB---_0LC0LF_0RD0LB_0LE0RF_1RF0LF_0RG1RA_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_177_13 : ~halts (TM_from_str "1RB---_0LC0LF_0RG0LD_0LE1LA_1RF1LB_0RG0RE_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0LG0RD_0RE1RA_1LF1RB_0LG0LE_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_177_14 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_0RE0RG_1LC0RF_1RD0RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RD1RB_0LE0LG_1RC0LF_1LD0LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
