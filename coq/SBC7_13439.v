(* SBC7_13439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_13439_00 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RF_1LE---_0RG1LF_1LA0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13439_01 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1LE_0LE---_0RG1LF_1LB1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13439_02 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1LE_0LE---_0RG1LF_1LE1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13439_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1LE_0LE---_0RG1LF_1RF1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13439_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1LF_0LE0LG_1LA0RB_1LE0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1RF_0RE0RG_1RA0LB_1RE0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13439_05 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD---_0LE0LB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13439_06 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RE_0LE0RA_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13439_07 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RE_1LA0LB_0RA0RF_0LA0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13439_08 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RE_1LA0LB_0RA0RF_0LA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13439_09 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1RC_1RE1RF_0RF0RD_1RG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13439_10 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE1RG_1LA1RF_0RB0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13439_11 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RA_0LE1RG_1RF1LE_1LB1LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13439_12 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RA_0LE1RG_1RF1LE_1RG1LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13439_13 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RG_1LE1LE_1LF0LE_0LA---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0LG_1RE1RE_1RF0RE_0RA---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13439_14 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
