(* SBC7_13896.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13896) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13896_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LF_1LA0RE_1RC1LA_---0LG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13896_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1LA0LF_1LD1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1RA0RF_1RD1RF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13896_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1LA0RC_1LF1LB_0LA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1RA0LC_1RF1RB_0RA1LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13896_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RG_1LE1RA_1RD0LF_0LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13896_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1LC_1LA0RD_1LB1RG_1LE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1RC_1RA0LD_1RB1LG_1RE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13896_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RC_0LA1LD_1LF0RA_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LC_0RA1RD_1RF0LA_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13896_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RC_0LA1LD_1LF0RA_0LA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LC_0RA1RD_1RF0LA_0RA1LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_13896_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RE_1LE0RG_1LB0RA_0LD---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_13896_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RE_1LE0RG_1LB0RA_0LD---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13896_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_0LD0RB_1RE0LA_0RF0LF_1LC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13896_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_0LD0RB_1RE0LA_0RF0LF_1LC1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13896_11 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LB1RD_0RE0RA_0LF---_1LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RB1LD_0LE0LA_0RF---_1RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13896_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0LA_0RE1RG_1LC1LF_0RD---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13896_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA0RD_1RF1RC_1LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA0LD_1LF1LC_1RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13896_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA0RG_1RF0RA_1LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA0LG_1LF0LA_1RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
