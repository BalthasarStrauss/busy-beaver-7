(* SBC7_10099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10099_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RD_1RE0LC_0LB0LA_1RB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10099_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RD_1RE0LC_0LB0LA_1RD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10099_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RD_1RE0LC_0LB0LA_1RF0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10099_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_0RE---_1LB0RA_1RE1LB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10099_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_0RE---_1LB1RE_1RE0LG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10099_05 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10099_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LE_1LC0RA_1LC1LF_0RC1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10099_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LE_1LC1RA_1LD0LC_1RD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RE_1RC1LA_1RD0RC_1LD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10099_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_0LE1RA_1LG1LA_---0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RF_0RE1LA_1RG1RA_---0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10099_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_0LE1RG_1LG1LA_---0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RF_0RE1LG_1RG1RA_---0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10099_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_10099_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LG_1RE1RG_1LF0RA_---0LC_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_10099_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RB_0LE1RA_0LB0LA_1RD0LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_10099_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RB_1LE0RA_---0LF_0LB0LA_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10099_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RD_0RE0RB_1LF0LE_0LC1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.
