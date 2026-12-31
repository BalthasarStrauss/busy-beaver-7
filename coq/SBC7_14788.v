(* SBC7_14788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14788_00 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA1LD_1RE0LG_1LB1RC_1LD---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA1RD_1LE0RG_1RB1LC_1RD---_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14788_01 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD---_1RA1RE_0LB0LA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14788_02 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0LA_1RG1LE_1LG0LF_0LD---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0RA_1LG1RE_1RG0RF_0RD---_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14788_03 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RB_0LA1LE_0RA1LF_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0LB_0RA1RE_0LA1RF_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14788_04 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD1RG_1RA1RE_0LB0LA_1LB1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14788_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_0RD0RG_1LE1RB_0LB1RA_0RD1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14788_06 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0LD_0LB1RE_1LB1RC_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA0RD_0RB1LE_1RB1LC_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14788_07 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA1RG_1RA1RE_0LB0LA_1LB1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14788_08 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RE0LE_1RB0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14788_09 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD1RF_0LF0RE_0RC1LA_1RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14788_10 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0LG_1LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14788_11 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0RC_0LE0RG_1LC1RF_1LB0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14788_12 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA1LE_0LB1LE_0LF0RE_1RB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA1RE_0RB1RE_0RF0LE_1LB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14788_13 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA1LF_0RE0LE_1LC1RG_0RA---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14788_14 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA1LG_0LB1LE_0LF---_1RB1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA1RG_0RB1RE_0RF---_1LB1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
