(* SBC7_16320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16320_00 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16320_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RD_1LE0RG_---0LF_0LA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16320_03 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LB0LF_0RE---_1LF0RG_0LG0LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RB0RF_0LE---_1RF0LG_0RG0RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16320_04 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD0LA_1RB1LA_0LF0LB_0LG0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD0RA_1LB1RA_0RF0RB_0RG0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16320_05 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD0LA_1RB1LA_0LF0LB_1LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD0RA_1LB1RA_0RF0RB_1RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16320_06 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1LD_1RB0RE_0LF0LG_1LA0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1RD_1LB0LE_0RF0RG_1RA0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16320_07 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1LG_1RF0LA_1LC0RB_0RE---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1RG_1LF0RA_1RC0LB_0LE---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [0] [0] [0;1;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16320_08 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1LG_1RF0LA_1LC0RB_0RE---_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1RG_1LF0RA_1RC0LB_0LE---_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [0] [0] [0;1;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16320_09 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1LG_1RF0LA_1LC0RB_0RE---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1RG_1LF0RA_1RC0LB_0LE---_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [0] [0] [0;1;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_10 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_0LA1LA_0LC0LF_0LG0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LA_0RA1RA_0RC0RF_0RG0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_11 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_0LA1LA_0LC0LF_0RC0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LA_0RA1RA_0RC0RF_0LC0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_12 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_0LA1LA_0LC0LF_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LA_0RA1RA_0RC0RF_1RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_13 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_0LF1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LA_0RF1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16320_14 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_1LF1LA_0LC0LG_0RG---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LA_1RF1RA_0RC0RG_0LG---_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
