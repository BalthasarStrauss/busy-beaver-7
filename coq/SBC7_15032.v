(* SBC7_15032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_0LE0RC_0RB0LF_1LA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_0RE0LC_0LB0RF_1RA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_0LE0RC_0RB0LG_1LD0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_0RE0LC_0LB0RG_1RD0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_0LE1LF_0RB0LC_0RC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_0RE1RF_0LB0RC_0LC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_1LE0LA_1LA1RF_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_1RE0RA_1RA1LF_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_1LE0LA_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_1RE0RA_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA1RB_0LE0RC_0RB0LG_1LD0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA1LB_0RE0LC_0LB0RG_1RD0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15032_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LC0LD_1RA1LE_0RE0LF_0LG---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15032_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE0LD_1RA0LB_0RF1LF_0RB0LG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15032_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG0LD_0RE0LB_1RA0RE_1LA---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15032_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0RD_0RF0LE_1LB---_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15032_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RB0LD_1RA1LE_0RE0LF_0LG---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15032_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RC1RD_1RA1LE_0RA0LD_0LG---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15032_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_1RE1LF_1RB0RA_1RG0LB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15032_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RG1RD_1RA1LE_0RA0LD_0LG---_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15032_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1RA1LF_1RA0LB_1LG0LB_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
