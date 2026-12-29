(* SBC7_4430.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4430) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4430_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LC1LA_1LE1RD_0RB1LF_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RC1RA_1RE1LD_0LB1RF_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4430_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LC1LA_1LE1RD_0RB1LF_0LA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RC1RA_1RE1LD_0LB1RF_0RA0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4430_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LD0LD_1LE1RF_1LA0LG_1LB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RD0RD_1RE1LF_1RA0RG_1RB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4430_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LD1LD_1RE1RF_0RB1RE_0LA---_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4430_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RD_1RF0LB_1LA0LA_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4430_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RD_1RF0LB_1LA0LB_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4430_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RD_1RF1RC_1LA0LB_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4430_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LD_0LE1RF_1RF1LB_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RD_0RE1LF_1LF1RB_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4430_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF0LD_1RA1LE_0RE0LC_0RA1RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4430_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF0RB_1RE0LB_0RB0RA_1LA0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4430_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF0RB_1RE0LB_0RB0RA_1LA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4430_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF0RB_1RE0LG_0RB0RA_1LA0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4430_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF0RB_1RE0LG_0RB0RA_1LA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_4430_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LA_---1RE_1RC0RF_1LG1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RF1RA_---1LE_1LC0LF_1RG1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4430_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LA_0RB0RE_1RD0RD_1LC1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
