(* SBC7_15675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15675_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD0RD_0LE0LG_1LA0LE_0RC1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RD0LD_0RE0RG_1RA0RE_0LC1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15675_01 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD1RC_1RF0LE_1LB---_0RA0RG_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15675_03 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15675_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RG0LD_0LE0RD_1LA0RC_1RE---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LG0RD_0RE0LD_1RA0LC_1LE---_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15675_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RG0LD_0LE1RE_1LA0RC_1RA---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LG0RD_0RE1LE_1RA0LC_1LA---_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15675_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RG1RD_0LE0RD_1LA0LE_1RC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LG1LD_0RE0LD_1RA0RE_1LC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15675_07 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA0LD_1LE0RE_0RF1LB_---1LA_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_1RA0RD_1RE0LE_0LF1RB_---1RA_1LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15675_08 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA0LD_1LE0RE_1RF1LB_---0RG_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_1RA0RD_1RE0LE_1LF1RB_---0LG_1LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_09 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1LD_0RE1RE_0RB0LF_0LD1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_10 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1LD_0RE1RE_0RB0LF_0RB1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_11 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1LD_0RE1RE_0RB0LF_1LA1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_12 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1LD_0RE1RF_0RB0LF_0RB0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_13 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1LD_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15675_14 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1RC_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
