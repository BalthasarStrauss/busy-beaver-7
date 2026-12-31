(* SBC7_12899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_00 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB---_0LG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB---_0RG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_01 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_02 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_03 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0RD_1RG1LE_1LF0RF_0LD1LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RD0LD_1LG1RE_1RF0LF_0RD1RA_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12899_04 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12899_05 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RG1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_0LF0RA_1LC1LC_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1RD_0RE1LE_0RF0LB_1LG0RA_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12899_08 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1RD_0RE1LE_0RF0LC_0LG0RA_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0RA0RE_1RF1LG_0RB0LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0LA0LE_1LF1RG_0LB0RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12899_10 : ~halts (TM_from_str "1RB---_1LC0LD_0RA1LA_0LF1LE_1RF0RG_0LC0RG_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LA1RA_0RF1RE_1LF0LG_0RC0LG_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12899_11 : ~halts (TM_from_str "1RB---_1LC0LD_0RG0LD_1LE1RF_1RF0LD_0RC0RA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12899_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RG0LD_1RE1RG_0LF0RA_1LD1LC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12899_13 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_0LG0RE_1RF1RA_1RD1RF_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12899_14 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_0LG0RE_1RF1RA_1RD1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
