(* SBC7_2239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2239_00 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_0LE0LB_0RF0RF_1RG1RD_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_0RE0RB_0LF0LF_1LG1LD_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2239_01 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_0LE0LB_1RD0RF_1RG0RD_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_0RE0RB_1LD0LF_1LG0LD_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2239_02 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_0LE0LB_1RD0RF_1RG0RF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_0RE0RB_1LD0LF_1LG0LF_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2239_03 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LB_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RD1RB_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2239_04 : ~halts (TM_from_str "1RB0LC_1LC---_0LE1RD_0RF0LA_1RD1LF_0LG0RC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RE1LD_0LF0RA_1LD1RF_0RG0LC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2239_05 : ~halts (TM_from_str "1RB0LC_1LC---_0RA0RD_0RG0LE_0LF1LF_1LD0LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2239_06 : ~halts (TM_from_str "1RB0LC_1LC---_0RA0RD_1LF0LE_1LD0RG_0RG0LE_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_07 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_1LE1RG_0LF0RC_1RC0LA_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_08 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_1LE1RG_0LF0RC_1RC0LA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_09 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_1LE1RG_0LF0RC_1RC0LA_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_2239_10 : ~halts (TM_from_str "1RB0LC_1LC---_0RD1LD_0LE0RF_1RF1LA_1RG0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_11 : ~halts (TM_from_str "1RB0LC_1LC---_0RE0LD_1RC0LA_0LA1RF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_12 : ~halts (TM_from_str "1RB0LC_1LC---_0RE0LD_1RC0LA_1LG1RF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_13 : ~halts (TM_from_str "1RB0LC_1LC---_0RF0LD_0LE1RA_1RC1LF_1LD0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2239_14 : ~halts (TM_from_str "1RB0LC_1LC---_0RF0LD_0LE1RA_1RC1LF_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
