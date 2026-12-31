(* SBC7_18860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_00 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0LA_1LE1RF_0LF---_1RC1LA_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE0RA_1RB0LF_0RC0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_02 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE0RA_1RB0LF_0RC0LF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_03 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE0RA_1RG1RF_0LB---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18860_04 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LE_0LC1RF_1LC1RE_1RB---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18860_05 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LE_1LC0RA_0LF---_1LD1LB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0RE_1RC0LA_0RF---_1RD1RB_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B G [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18860_06 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LE_1LC0RA_0LF---_1LD1LB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0RE_1RC0LA_0RF---_1RD1RB_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B G [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_07 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD1LE_0RE1LA_1LF0RF_0LC0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD1RE_0LE1RA_1RF0LF_0RC0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18860_08 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD1RD_0LE0RA_1LG0LF_1LE1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18860_09 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD1RG_1LE1RD_1LF0LD_1RC---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_10 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD1LE_1LB1RF_0LF---_0RG0LC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_11 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD1LE_1LE1RF_0LF---_0RG0LC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_12 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA1RC_1LE1RF_0LF---_0RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_13 : ~halts (TM_from_str "1RB0RB_0RC0RF_0LD---_0RE0LG_1LA1RE_1LC1RD_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18860_14 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD1RE_0LE0LF_1RB0LB_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
