(* SBC7_5248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_00 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_01 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_02 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5248_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_1LE0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_1RE0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_05 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1RG_0LC1RF_0RA---_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1LG_0RC1LF_0LA---_0RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5248_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1RG_0LC1RF_0RA---_1LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1LG_0RC1LF_0LA---_1RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_5248_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0LD_0RA0LA_1RG1LF_0LC---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_5248_09 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0LD_0RA0LA_1RG1LF_0LC---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5248_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_1LE0LG_0LC1RF_0RA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0RD_1RE0RG_0RC1LF_0LA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5248_11 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_1LE1LF_0LC1RF_0RA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0RD_1RE1RF_0RC1LF_0LA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5248_12 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF1LD_1LE1LC_0LC1RG_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF1RD_1RE1RC_0RC1LG_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5248_13 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF1LD_1LE1RF_0LC1RG_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF1RD_1RE1LF_0RC1LG_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5248_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB---_0RA0RA_0LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB---_0LA0LA_0RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
