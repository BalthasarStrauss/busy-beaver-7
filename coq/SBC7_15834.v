(* SBC7_15834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_00 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_01 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15834_02 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15834_03 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF1RD_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15834_04 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF1RD_0RG0LF_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_15834_05 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_1LA0RF_1LC---_1LG0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_1RA0LF_1RC---_1RG0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LG_1LE1RB_1RC0LF_1LA1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RG_1RE1LB_1LC0RF_1RA1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15834_07 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RA_0RE0RF_0LF---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0LA_0LE0LF_0RF---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15834_08 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RE_0RE0RC_0LF0LG_1LA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0LE_0LE0LC_0RF0RG_1RA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15834_09 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RG_1LA1RF_1RA0LD_0RE0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15834_10 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LA_1LA1RB_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RA_1RA1LB_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15834_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LA_1LA1RB_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RA_1RA1LB_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_12 : ~halts (TM_from_str "1RB1LE_0LB1LC_0RD0LG_0LG0RE_0RF---_1LA1RC_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_13 : ~halts (TM_from_str "1RB1LE_0LB1LC_0RD0LG_0LG0RE_0RF---_1LD1RC_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15834_14 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0LC_1RE1RF_0LA1LA_0RG---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
