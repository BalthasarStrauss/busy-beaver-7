(* SBC7_15854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15854_00 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_1LA0RF_0RF1RD_0RB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15854_01 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_1LA0RF_0RF1RD_0RB0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15854_02 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RB1RD_0RE---_1LF0RB_0LA0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LB1LD_0LE---_1RF0LB_0RA0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15854_03 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RD1RD_0RE---_1LF0RB_0LA0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LD1LD_0LE---_1RF0LB_0RA0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15854_04 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15854_05 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_1LB1LC_0RD0LF_0LB0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_1RB1RC_0LD0RF_0RB0LC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15854_06 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RF0RD_0LE0RF_1LB1RC_0RE1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15854_07 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RG0RD_1LE1RF_1RA0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15854_08 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RG1RD_1LE1RF_0RF0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15854_09 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RD1LD_1RB0RG_0LF1LA_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LD1RD_1LB0LG_0RF1RA_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15854_10 : ~halts (TM_from_str "1RB1LE_0LC1LA_1LD1LC_1LA1LB_0RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_1RD1RC_1RA1RB_0LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15854_11 : ~halts (TM_from_str "1RB1LE_0LC1LA_1LD1LC_1RD1LB_0RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_1RD1RC_1LD1RB_0LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15854_12 : ~halts (TM_from_str "1RB1LE_0LC1LA_1LF0LD_0RE0RF_0LC0LG_1RD0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_1RF0RD_0LE0LF_0RC0RG_1LD0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15854_13 : ~halts (TM_from_str "1RB1LE_0LC1LB_1LD1RD_0RE---_1LF0RG_0LA0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RB_1RD1LD_0LE---_1RF0LG_0RA0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_15854_14 : ~halts (TM_from_str "1RB1LE_0LC1LB_1LF1LD_1RC1RE_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RB_1RF1RD_1LC1LE_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
