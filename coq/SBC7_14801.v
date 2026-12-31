(* SBC7_14801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14801_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1LG_0LE---_1RA0LF_1LG1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14801_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1RD_0LE---_1RA0LF_1LG1LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14801_02 : ~halts (TM_from_str "1RB0RE_0LB0LC_0RD1RE_1LA1LG_0RF0LF_1LD1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14801_03 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD0LG_0LA1LE_1RF0LA_1LC1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD0RG_0RA1RE_1LF0RA_1RC1LD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14801_04 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RD_1LA0RF_1LC0LE_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LD_1RA0LF_1RC0RE_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14801_05 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RD_1LA0RG_0LG0LF_1LC---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LD_1RA0LG_0RG0RF_1RC---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14801_06 : ~halts (TM_from_str "1RB0RE_0LB1LC_1RD0LF_---1RE_1LF1RD_0LA0RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1LD0RF_---1LE_1RF1LD_0RA0LG_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14801_07 : ~halts (TM_from_str "1RB0RE_0LB1LC_1RD0LG_0RF0LE_1LG1RD_1RA---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1LD0RG_0LF0RE_1RG1LD_1LA---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14801_08 : ~halts (TM_from_str "1RB0RE_0LB1LC_1RD0LG_1RA1LE_1LG1RF_---0RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1LD0RG_1LA1RE_1RG1LF_---0LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14801_09 : ~halts (TM_from_str "1RB0RE_0LB1RC_0RD0LG_1LE1RA_0LF---_1RG0LC_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14801_10 : ~halts (TM_from_str "1RB0RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14801_11 : ~halts (TM_from_str "1RB0RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14801_12 : ~halts (TM_from_str "1RB0RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14801_13 : ~halts (TM_from_str "1RB0RE_0LC---_0LE0RD_0RE0LB_1RF1LG_0RG0LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_0RE0LD_0LE0RB_1LF1RG_0LG0RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14801_14 : ~halts (TM_from_str "1RB0RE_0LC---_0LE0RD_1LB1RF_1RF1RB_1RF0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
