(* SBC7_14924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_00 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LG1RD_---0RE_0LF1RB_0RB0LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RG1LD_---0LE_0RF1LB_0LB0RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RC0LD_1RA1LE_0LF0RB_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0LC0RD_1LA1RE_0RF0LB_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA1LE_0LD1RC_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA1LE_0RG1RC_0LD0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_04 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RF0LD_1RA1LE_1RG1RC_0LD0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14924_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1LA0LG_0RD1RF_0RG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1RA0RG_0LD1LF_0LG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14924_06 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1RC0LG_1RD1RF_0RG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1LC0RG_1LD1LF_0LG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14924_07 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1RC0LG_1RD1RF_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1LC0RG_1LD1LF_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14924_08 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LB_1RC0LG_1RD1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RB_1LC0RG_1LD1LF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14924_09 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RA0LD_0RB1LE_0LF0RB_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1LA0RD_0LB1RE_0RF0LB_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14924_10 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RD0LB_0LG0RE_1RF0LD_0RD0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14924_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1RA0LF_0RG1RC_1RB0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_14924_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD1LA_1LE0RC_1RF0LB_---0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD1RA_1RE0LC_1LF0RB_---0LG_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14924_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LF_1RF1LE_1LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RF_1LF1RE_1RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14924_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_0RF1LE_0LA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_0LF1RE_0RA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
