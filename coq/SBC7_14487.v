(* SBC7_14487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LB_0LG0LF_0RG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1RB_0RG0RF_0LG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14487_01 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LG_0LF0RB_0LD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1RG_0RF0LB_0RD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14487_02 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LG_0LF0RB_1RE0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1RG_0RF0LB_1LE0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14487_03 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1RF_0LF0RB_1LG0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1LF_0RF0LB_1RG0RD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14487_04 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1RA1LE_0RG1RF_0RD1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14487_05 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1RC0RB_1LF1RG_1LC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_06 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB0RG_0LC0RF_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB0LG_0RC0LF_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14487_07 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LF_0LC1RF_1LG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RF_0RC1LF_1RG---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LF_0LC1RF_1LG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RF_0RC1LF_1RG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14487_09 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RD0LB_1RF1RA_0LA0RD_0RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB0RE_1RA0LG_0LC0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB0LE_1LA0RG_0RC0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB0RE_1RA0LG_0LC0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB0LE_1LA0RG_0RC0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB0RE_1RA1LG_0LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB0LE_1LA1RG_0RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14487_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB0RE_1RA1LG_0LC0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB0LE_1LA1RG_0RC0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14487_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB1LE_0RA1LG_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB1RE_0LA1RG_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
