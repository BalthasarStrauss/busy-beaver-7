(* SBC7_14023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14023_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0RD_0RG1LE_0LF0RB_1RD1LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---0LD_0LG1RE_0RF0LB_1LD1RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14023_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA0LD_1RE0RB_0RF0RF_0RG1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14023_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA0RD_1RE0LD_0RF0RG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14023_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA0RD_1RE0LD_0RF0RG_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14023_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_0RA---_0LF1RA_1LG0RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_0LA---_0RF1LA_1RG0LE_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14023_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_0RA---_0LF1RA_1LG1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_0LA---_0RF1LA_1RG1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14023_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LC_1LA---_1LF0RG_1LA1RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RC_1RA---_1RF0LG_1RA1LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14023_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LC_1LA---_1LF0RG_1LA1RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RC_1RA---_1RF0LG_1RA1LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14023_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LC_1LA0RG_1LD0RF_1RB1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RC_1RA0LG_1RD0LF_1LB1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14023_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LC_1LA0RG_1LD0RF_1RB1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RC_1RA0LG_1RD0LF_1LB1RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14023_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LC_1LA1RG_1LD0RF_1RB1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RC_1RA1LG_1RD0LF_1LB1RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14023_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1RE1LC_0RC1RG_1RA1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14023_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0RD_0LA1LE_0LF1LG_1RG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF0LD_0RA1RE_0RF1RG_1LG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14023_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1RD_---0LA_0LF1LG_1RG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1LD_---0RA_0RF1RG_1LG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14023_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1RD_0RB0LA_0LF1LG_1RD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1LD_0LB0RA_0RF1RG_1LD1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
