(* SBC7_12655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12655_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1RD_0LF0RD_1RA1LD_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12655_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1RD_1RD0LF_1RA1LD_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12655_02 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RD_1RE0RE_1LF1LB_0LD1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA1LD_1LE0LE_1RF1RB_0RD1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12655_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_1RB0LE_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12655_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1LA_0LE0RD_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD1RA_0RE0LD_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12655_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0RC0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_12655_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE1LF_0LG0RF_0RB0RF_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12655_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RA_0RE0LD_1LF1RG_0LC0RD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12655_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LG1LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RG1RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12655_09 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RD_1LE0RG_1LG0LF_1RB0LB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD0LD_1RE0LG_1RG0RF_1LB0RB_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12655_10 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LB_0LC0LA_0RG1RC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RB_0RC0RA_0LG1LC_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12655_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_0LD1RC_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_0RD1LC_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12655_12 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_0LD1RF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_0RD1LF_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12655_13 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_1RC1RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_1LC1LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12655_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_0LD0RE_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_0RD0LE_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
