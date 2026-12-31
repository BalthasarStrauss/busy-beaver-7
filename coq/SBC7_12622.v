(* SBC7_12622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12622_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_1RB0RA_1RA0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12622_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1RE1LD_0LA1RF_---1LB_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12622_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1RE---_1LF0LF_1LA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1LE---_1RF0RF_1RA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12622_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG1RD_1RF1LE_---1RF_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12622_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RG1LA_0RA0LE_1LF0RC_1LD0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LG1RA_0LA0RE_1RF0LC_1RD0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E F [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12622_05 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_0RE0LA_0LF0RG_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12622_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RE1RD_1LA0RE_0RB0LF_1LA0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12622_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_0LG0RA_0RE0LB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12622_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12622_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1LB_0LF0RE_---0RC_0LA0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1RB_0RF0LE_---0LC_0RA0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12622_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LF_0LE1RA_---0LF_0RA1LF_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12622_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12622_12 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1RC_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LD1LC_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12622_13 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0LE0RC_0RF0LG_1LG---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_0RE0LC_0LF0RG_1RG---_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12622_14 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
