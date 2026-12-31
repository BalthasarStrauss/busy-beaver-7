(* SBC7_15089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15089_00 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_1LG1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15089_01 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_1RB1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15089_02 : ~halts (TM_from_str "1RB0RG_0LB0LC_1LD1RE_0LE---_1RF0LG_0RC1LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15089_03 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15089_04 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15089_05 : ~halts (TM_from_str "1RB0RG_0LB0RC_0RD---_0LE1LF_1LF0LC_1RA0LG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0LC_0LD---_0RE1RF_1RF0RC_1LA0RG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15089_06 : ~halts (TM_from_str "1RB0RG_0LB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15089_07 : ~halts (TM_from_str "1RB0RG_0LB0RC_1LD1RE_0LE---_0RF0LA_1LA1RF_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15089_08 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA1RF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15089_09 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD0LB_1RE0RB_1RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15089_10 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD0LG_1RE0RB_0RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15089_11 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD0LG_1RE0RB_1RB1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15089_12 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD0LG_1RE0RB_1RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15089_13 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_---0RE_1RA---_0LA0RC_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_---0LE_1LA---_0RA0LC_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15089_14 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_---0RE_1RA---_0LA0RC_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_---0LE_1LA---_0RA0LC_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
