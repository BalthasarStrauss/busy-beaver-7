(* SBC7_20237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20237_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RF0LD_0RE1RG_0LB0RA_1RA0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LE0LD_1LA---_1RF0LG_0RB0RF_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_0LC1LF_0LB0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_0RC1RF_0RB0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20237_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0RD_1LG0RB_1RG0RF_0LG---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_20237_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_0LE0LB_1LF0RA_1LG---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RD0RC_0RE0RB_1RF0LA_1RG---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10111 d1=10110 d1a=1 *)
Lemma sbc7_20237_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LE0LD_1LC0LB_1RA1RF_1RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;0] [1] [1;0;1;1;1] [1;0;1;1;0] [0;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_20237_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA0LE_0RF1LG_1LG1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [0] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_20237_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1LG1RC_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20237_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_1RF---_1LC0RC_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RF0LD_1LA---_1RB1LF_0LB0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LF0RD_1RA---_1LB1RF_0RB0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20237_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_0LB1LG_1LB0RA_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_0RB1RG_1RB0LA_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_0LE0LA_1RC0LC_0RG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_0LE1RC_1RC0LC_0RG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20237_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE0RB_1RB0LF_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE0LB_1LB0RF_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
