(* SBC7_13048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13048_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LB1RD_1RC1LE_---0LF_1LA0LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RB1LD_1LC1RE_---0RF_1RA0RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13048_01 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LC1RD_0RF1LE_---0LF_1LA0LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RC1LD_0LF1RE_---0RF_1RA0RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE0LD_1RE1RF_0RF0RB_0LA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0RB0LA_0RD0RF_1LE1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_04 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LE0RD_1RF0LC_1RC0RB_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_05 : ~halts (TM_from_str "1RB0LA_1LC1LF_---0RD_1RG0LE_1LA0RD_0RE1RC_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_06 : ~halts (TM_from_str "1RB0LA_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE0LD_1RE1RG_0RB0LF_0RG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_0RG0RD_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_11 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13048_12 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LF0RB_---0RF_1RG0RD_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_13 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0RD0RB_---0RF_1RG0LD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13048_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1LG0RB_---0RF_1RG0RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
