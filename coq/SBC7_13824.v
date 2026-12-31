(* SBC7_13824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13824_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RG1RD_0LA---_0RF1RD_1LB1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13824_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA0LD_0RE---_1LC0RF_1RE0RG_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA0RD_0LE---_1RC0LF_1LE0LG_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13824_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA0RD_0LE---_0RC1LF_0LG0RC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA0LD_0RE---_0LC1RF_0RG0LC_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13824_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA0RD_1RC1LB_1LF---_1LG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA0LD_1LC1RB_1RF---_1RG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13824_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LD_1RG---_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13824_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LE0RB_1RG0RD_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13824_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0LB_1LA---_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13824_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0LC_1LA0RG_0RD0LC_0LC1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_0LE0RC_1LA1RE_0RG1LC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RB_0RG1LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RB_0RG1LC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RD_0RG1LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RD_0RG1LC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RE_0RG1LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13824_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA0RC_1LA1RE_0RG1LC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
