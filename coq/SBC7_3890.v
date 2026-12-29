(* SBC7_3890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3890_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE1LG_0LA1LF_1LG---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE1RG_0RA1RF_1RG---_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3890_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1RC1LE_0LA1LF_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1LC1RE_0RA1RF_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3890_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1RC1LE_0LA1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1LC1RE_0RA1RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3890_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RG_1LD1RE_0LA0RB_1LE1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=00101 *)
Lemma sbc7_3890_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC1LD_0LE0RF_1LA0RA_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RC1RD_0RE0LF_1RA0LA_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=00101 *)
Lemma sbc7_3890_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC1LD_0LE1RF_1LA0RA_1LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RC1RD_0RE1LF_1RA0LA_1RG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_3890_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE0LG_1RA1LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_1RE0RG_1LA1RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LA_0LD1RD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RA_0RD1LD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LA_0LD1RD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RA_0RD1LD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3890_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LA_0LD1RD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RA_0RD1LD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3890_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE0LG_0LD1LF_1RC---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE0RG_0RD1RF_1LC---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3890_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE1LF_0LD0LA_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE1RF_0RD0RA_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
