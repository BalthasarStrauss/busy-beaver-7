(* SBC7_14043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14043_00 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LE0RD_---0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_0RE0LD_---0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14043_01 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LG1RD_1LA0LC_1LD0RA_0LE1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_0RG1LD_1RA0RC_1RD0LA_0RE1LF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14043_02 : ~halts (TM_from_str "1RB0LE_1LC1LF_0RD1LB_0RB1LE_0LF0RE_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_0LD1RB_0LB1RE_0RF0LE_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_03 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RB_1LB---_0RG1RF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_04 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RB_1LB---_0RG1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_05 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RB_1LB---_0RG1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_06 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RG_1LB---_0RG1RF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_07 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RG_1LB---_0RG1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14043_08 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA1LD_0RA0RG_1LB---_0RG1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14043_09 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD0RD_0RA0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD0LD_0LA0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14043_10 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0RC_1LA1RC_1RE1LF_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD0LC_1RA1LC_1LE1RF_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14043_11 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RF1LD_0RE1RG_1LB0RA_---0RD_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14043_12 : ~halts (TM_from_str "1RB0LE_1LC1LG_---0RD_0LA1LE_0LF---_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_---0LD_0RA1RE_0RF---_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14043_13 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RE0RD_0LA1LE_0LF---_1RA1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0LE0LD_0RA1RE_0RF---_1LA1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14043_14 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD1LC_0RE0LB_0RE0LF_1RG---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD1RC_0LE0RB_0LE0RF_1LG---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
