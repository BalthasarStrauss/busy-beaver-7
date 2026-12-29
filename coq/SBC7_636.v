(* SBC7_636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_636_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RC0RE_1RG0LF_1LE1RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_636_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RC0RE_1RG0LF_1LE1RD_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_636_02 : ~halts (TM_from_str "1RB---_1LC0RC_1LD0LD_0RE0RG_0LB1RF_0RB1RA_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_636_03 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1RB_1RE1LF_1LD1RE_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RD1LB_1LE1RF_1RD1LE_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_636_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1RB_1RE1LF_1LD1RE_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RD1LB_1LE1RF_1RD1LE_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_636_05 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RA_0RF0LF_1LE1RG_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_636_06 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RA_0RF0LF_1RG1RG_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_636_07 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RA_0RF1RB_1RG0LE_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_636_08 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1RF_1RF0RD_0RC0RG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_636_09 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1RD_1LA0RC_1RF1LG_1LE1RF_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE1LD_1RA0LC_1LF1RG_1RE1LF_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_636_10 : ~halts (TM_from_str "1RB---_1LC0RC_1LG0RD_1LA0LE_0RF0LG_0RD1LC_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RG0LD_1RA0RE_0LF0RG_0LD1RC_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_636_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1LA_0RE1RD_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD1RA_0LE1LD_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_636_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LE0LE_1RF1LG_0RA0RF_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_636_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LE0RG_1RF1LG_0RA0RF_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_636_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0RC1LF_1LD1RD_0LD1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0LC1RF_1RD1LD_0RD1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
