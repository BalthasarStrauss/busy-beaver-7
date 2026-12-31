(* SBC7_15779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15779_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1LD_0LE0LF_1LF1LB_1LG0LA_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_---1RD_0RE0RF_1RF1RB_1RG0RA_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15779_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA0LD_0LE0LF_1RF1LB_0RB---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_0LA0RD_0RE0RF_1LF1RB_0LB---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA0RA_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA0RD_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1LB_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1LC_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1LD_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RA_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RD_0RF1RE_1LA0LC_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RD_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15779_10 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RB1RA_---0LE_1LF0LA_1LB0RF_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_0LB1LA_---0RE_1RF0RA_1RB0LF_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15779_11 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RC0LD_1RE1LF_0RF0LC_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_0LC0RD_1LE1RF_0LF0RC_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RC1LD_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15779_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0RA_0RE1RC_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15779_14 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0RA_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
