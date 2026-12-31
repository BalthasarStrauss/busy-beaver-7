(* SBC7_19726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19726_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RF_1LA0LG_0LD1LB_1RE1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LF_1RA0RG_0RD1RB_1LE1LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19726_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RG_0LE---_1LG0LF_0RE0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LG_0RE---_1RG0RF_0LE0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19726_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RG_0LE---_1LG1LF_0LA0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LG_0RE---_1RG1RF_0RA0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19726_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LC_1LA0LB_0LD0LG_0RF1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RC_1RA0RB_0RD0RG_0LF1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19726_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LC_1LA1LD_0LD0LG_0RF1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RC_1RA1RD_0RD0RG_0LF1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19726_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LC_1LA1LD_0LD0LG_0RF1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RC_1RA1RD_0RD0RG_0LF1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19726_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LC_1LA1LG_0LD0LG_0RF1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RC_1RA1RG_0RD0RG_0LF1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19726_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0RC1RG_0LG0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19726_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0RC1RG_0RC0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19726_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LA_0LA1RD_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_19726_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LA0RD_1RC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_19726_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LA1RD_1RC---_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19726_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LC0RD_0RE---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19726_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LC0RD_1RD---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19726_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RE_0LA0RG_0RC---_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
