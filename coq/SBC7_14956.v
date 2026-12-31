(* SBC7_14956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_00 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LG_1LE0RG_0LB---_0LC0RA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RG_1RE0LG_0RB---_0RC0LA_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14956_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LG_1LE1LA_0LB0RE_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RG_1RE1RA_0RB0LE_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_02 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LG_1LE1LA_0LB0RG_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RG_1RE1RA_0RB0LG_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LG_1LE1LA_0LB1LC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RG_1RE1RA_0RB1RC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_04 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0LF_0LB0LA_0LD---_0LA0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14956_05 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD0RF_1LB0RE_0RC0LE_1RD---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14956_06 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD0RF_1LA0RB_0LD1LF_0LB---_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_07 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD1LA_0RE0LF_1LF0RF_0LC1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD1RA_0LE0RF_1RF0LF_0RC1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14956_08 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1RE_0LA1LB_1LF0LC_0LG0RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14956_09 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1LA_1RE0LD_0RF1RB_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_10 : ~halts (TM_from_str "1RB0RE_1RC1RB_0LD---_1RE0LD_1RF1RG_0LG1LA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14956_11 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RF_0LA1LA_1LB0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14956_12 : ~halts (TM_from_str "1RB0RE_1RC1RC_0LD---_1RE0LD_1RF1RG_0LG1LA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14956_13 : ~halts (TM_from_str "1RB0RE_1RC1RC_0LD---_1RE0LE_0RG1LF_0RB0RA_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14956_14 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LD_1RA0LE_1LF0RD_1LD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RD_1LA0RE_1RF0LD_1RD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
