(* SBC7_15387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15387_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA1LD_0RF1RG_0LC0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15387_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA1LD_0RF1RG_0LC0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15387_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA1LD_0RF1RG_1LG0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15387_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA1LD_0RF1RG_1LG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15387_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LA_0LE0LG_0RF0LD_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RA_0RE0RG_0LF0RD_1RA1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15387_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_0RD1RE_1RA1RF_0RC---_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15387_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_1RD1RE_1RA1RF_0RC---_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15387_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LF_1RA0RE_0RC---_0LA0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RF_1LA0LE_0LC---_0RA0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15387_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LF_1RA0RE_0RC---_0LA0LG_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RF_1LA0LE_0LC---_0RA0RG_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15387_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LF_1RA0RE_0RC---_0LA0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RF_1LA0LE_0LC---_0RA0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15387_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LF_1RA0RE_0RC---_0LA0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RF_1LA0LE_0LC---_0RA0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15387_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LF_1RA0RE_0RC---_0LA0LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RF_1LA0LE_0LC---_0RA0RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15387_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LG_1RA1LE_---1RF_0RC1RF_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15387_13 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_0RE0LG_1LA0RG_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15387_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_0RE0LG_1LA1RF_1LG1RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
