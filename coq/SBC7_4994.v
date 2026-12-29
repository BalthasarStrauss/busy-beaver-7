(* SBC7_4994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_4994_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LC_1LE0RB_1RD0LF_1LD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RC_1RE0LB_1LD0RF_1RD0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4994_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LD_1LE---_0LF1LE_1RA1RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4994_02 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_4994_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_1LE0RB_1RD0LF_1LD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RE_1RE0LB_1LD0RF_1RD0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4994_04 : ~halts (TM_from_str "1RB0RB_1LA0LC_0LD---_1RE1LF_0RF0LB_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_05 : ~halts (TM_from_str "1RB0RB_1LA0LC_0LD1LF_0LE0RB_1RF1LG_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0RC_0RD1RF_0RE0LB_1LF1RG_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_06 : ~halts (TM_from_str "1RB0RB_1LA0LC_0LD1LG_0LE0RF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0RC_0RD1RG_0RE0LF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_07 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0LF_0RE---_1LF0RF_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0RF_0LE---_1RF0LF_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_08 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RF_1LE---_1RC0LF_0RC1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4994_09 : ~halts (TM_from_str "1RB0RB_1LA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_10 : ~halts (TM_from_str "1RB0RB_1LA0RC_0RD1LA_1LE1RF_0LF---_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_4994_11 : ~halts (TM_from_str "1RB0RB_1LA0RC_1RD1RB_0RE1RA_1LD0LF_0LG---_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_4994_12 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LE_0LB1LD_1RE0RF_0RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RE_0RB1RD_1LE0LF_0LG---_1LD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4994_13 : ~halts (TM_from_str "1RB0RB_1LB0RC_0RD1LA_1LE1RF_0LF---_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4994_14 : ~halts (TM_from_str "1RB0RB_1LC---_0LF1RD_1LF0RE_1RC0RB_0LA0RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
