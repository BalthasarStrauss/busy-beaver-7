(* SBC7_19693.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19693) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19693_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA1RF_0LF0LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA1LF_0RF0RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA1RF_0LF0LG_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA1LF_0RF0RG_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RF_0LA---_0LA0RG_1RB1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RF_0LA---_0LA0RG_1RB1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RF_0LA---_0LF0RG_1RB1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19693_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0LA_0LA1RF_0LD0LG_1LD0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19693_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0LA_0LA1RF_0LD1LG_0RB---_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19693_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0LA_0LA1RF_0LD1LG_0RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19693_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RE_0LA1RF_0LD0LG_1LD0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19693_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1LC_1LA0RE_1LF0LG_1LB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1RC_1RA0LE_1RF0RG_1RB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19693_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1LC_1LA1RB_1LF0RB_1LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1RC_1RA1LB_1RF0LB_1RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19693_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD1RG_0LA0RD_1LF---_1LD0LC_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD1LG_0RA0LD_1RF---_1RD0RC_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LG_0RE0RC_0LB1LF_0LA1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RG_0LE0LC_0RB1RF_0RA1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19693_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LG_0RE0RD_0LB1LF_0LA1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RG_0LE0LD_0RB1RF_0RA1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19693_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0LB_0LB0LG_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA0RB_0RB0RG_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
