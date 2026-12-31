(* SBC7_17485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0RG0LF_0LC0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0LG0RF_0RC0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_1RG0LF_0LC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_1LG0RF_0RC0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0RC0LF_0LC0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0LC0RF_0RC0LD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0RC0LF_0LC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0LC0RF_0RC0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_1RA0LF_0LC0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_1LA0RF_0RC0LD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_1RA0LF_0LC0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_1LA0RF_0RC0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LG_0LC0LF_0LG---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RG_0RC0RF_0RG---_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RD_0LC0LF_1LG---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LD_0RC0RF_1RG---_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RE_0LC0LF_0LG---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LE_0RC0RF_0RG---_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RF_0LC1LA_1RG1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LF_0RC1RA_1LG1RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17485_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA0RD_0LC1LF_0LG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA0LD_0RC1RF_0RG---_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17485_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_0LG0RB_1RA1LD_0LE---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_0RG0LB_1LA1RD_0RE---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17485_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_0LB1RE_0LC0LG_1LE0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_0RB1LE_0RC0RG_1RE0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17485_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_0LB1RE_0LC1LG_1LE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_0RB1LE_0RC1RG_1RE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
