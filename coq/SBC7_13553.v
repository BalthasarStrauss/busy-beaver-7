(* SBC7_13553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13553_00 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RG_1RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13553_01 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RG_1RG1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13553_02 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RG_1RG1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13553_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0RG_1LF0LE_---0LD_0LA1LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD0LG_1RF0RE_---0RD_0RA1RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13553_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_1RD0RG_0LE0RG_---1LF_1LB0LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_1LD0LG_0RE0LG_---1RF_1RB0RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13553_05 : ~halts (TM_from_str "1RB0LC_1RC0LC_0LD1RE_0LA1LD_1RF1RB_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_06 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_07 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0LF_1LE1RG_0LB0RF_0RD---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_08 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0RF_1LE1RG_0LB0RC_0LD---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_09 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_10 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13553_11 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13553_12 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RF1LE_---0RA_0LA0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LF1RE_---0LA_0RA0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13553_13 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD1RE_0LG1RB_0RF---_1LD0RD_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13553_14 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1LG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.
