(* SBC7_392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_392_00 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RB1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_392_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RG1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_392_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LC_1RG0LE_0RA0LF_1RC1RA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_392_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LB0LE_0RF0RC_1RD0RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RB0RE_0LF0LC_1LD0LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_392_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LC1RG_0RF0RE_1RD1RC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_392_05 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE0RG_0RF0LB_1LB0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE0LG_0LF0RB_1RB0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_392_06 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_1LB1RD_0RF1RG_0RA0RE_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_392_07 : ~halts (TM_from_str "1RB---_0LC0RA_0LD1RD_1RE0LF_1LD0RA_0LE0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0RD1LD_1LE0RF_1RD0LA_0RE0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_392_08 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_1RE0LF_0RF0RG_1LE0LC_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_392_09 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_392_10 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_392_11 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_392_12 : ~halts (TM_from_str "1RB---_0LC0RB_0RF1LD_1RC0LE_1LC1RG_1RE0LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_392_13 : ~halts (TM_from_str "1RB---_0LC0RB_0RF1LD_1RC0LE_1LC1RG_1RE1LA_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_392_14 : ~halts (TM_from_str "1RB---_0LC0RC_1RA0RD_0LE1RG_1LF0RE_1LB0LE_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LA0LD_0RE1LG_1RF0LE_1RB0RE_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
