(* SBC7_12658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12658_00 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_0LE0RG_1RF1LC_0RA0RB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_0RE0LG_1LF1RC_0LA0LB_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12658_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RD_0LE0RA_1LA1LF_0LG1RG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LD_0RE0LA_1RA1RF_0RG1LG_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12658_02 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12658_03 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LA_1LD0LE_0LF0LG_1LA0RA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RA_1RD0RE_0RF0RG_1RA0LA_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12658_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LD_1RB1LF_1RC0RG_0LB0LD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_12658_05 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_0LE1LG_1RD0LF_1RA1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12658_06 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RE_1RE1LC_0RF0LF_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12658_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG1RE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12658_08 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12658_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE1RG_1RB0LF_0RC1LD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12658_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1LE0LD_1LF1LC_0LA0LD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LG_1RE0RD_1RF1RC_0RA0RD_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12658_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12658_12 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12658_13 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LA_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12658_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RE_1RC0LF_0RD0LA_0LC1LA_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
