(* SBC7_16785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01101 d1=01001 d1a=01 *)
Lemma sbc7_16785_00 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_0RD0LF_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;1;1;0;1] [0;1;0;0;1] [1;1;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_16785_01 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_0RG0LF_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_0LG0RF_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_16785_02 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_1RD0LF_1LG1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_1RG1RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_16785_03 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_1RD0LF_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16785_04 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RA1LD_0LB1RE_1LB0LC_0LE0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_0LA1RD_0RB1LE_1RB0RC_0RE0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16785_05 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LA0RE_1RA1LA_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16785_06 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LA0RE_1RA1RC_0LD0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16785_07 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LA0RE_1RA1RC_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16785_08 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LA0RE_1RA1RC_0LG0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16785_09 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LA1RE_1RA1RC_---0LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16785_10 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RE0LD_1RE1RC_1LB0RA_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_0LE0RD_1LE1LC_1RB0LA_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16785_11 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD0LB_1LE0LC_1RF---_1RA1LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RD0RB_1RE0RC_1LF---_1LA1RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16785_12 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD0LB_1LE0RF_0RA1LB_1RD1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RD0RB_1RE0LF_0LA1RB_1LD1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16785_13 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0LC_0LF0RA_0RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0RC_0RF0LA_0LG---_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16785_14 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RA---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LA---_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
