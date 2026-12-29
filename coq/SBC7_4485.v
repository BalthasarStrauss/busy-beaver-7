(* SBC7_4485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4485_00 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD1LC_1LE0RE_0RC0LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD1RC_1RE0LE_0LC0RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4485_01 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RE0RD_0LB0RE_0RF0LF_1LG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LE0LD_0RB0LE_0LF0RF_1RG0LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_02 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE0RA_1RF0LB_1RF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE0LA_1LF0RB_1LF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_03 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE0RA_1RF0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE0LA_1LF0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_04 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE0RB_1RF0LB_1RF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE0LB_1LF0RB_1LF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_05 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE0RB_1RF0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE0LB_1LF0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_06 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_07 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1RF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1LF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_08 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4485_09 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LG_1RF0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RG_1LF0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4485_10 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LE0RD_1RC0RD_1RC0LF_1LA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1RE0LD_1LC0LD_1LC0RF_1RA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4485_11 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LE0RD_1RC0RD_1RC0LF_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1RE0LD_1LC0LD_1LC0RF_1RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4485_12 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LE0RD_1RC0RD_1RC0LF_1LA0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1RE0LD_1LC0LD_1LC0RF_1RA0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4485_13 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LA_1RG0RE_0LD1RF_---0RG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4485_14 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1RD_1RF0LE_0LA0RD_1LA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1LD1LD_1LF0RE_0RA0LD_1RA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
