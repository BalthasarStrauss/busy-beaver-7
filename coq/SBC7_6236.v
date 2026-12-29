(* SBC7_6236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6236_00 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE1RF_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6236_01 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_1LE0RC_1RF0LE_1LD0RG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6236_02 : ~halts (TM_from_str "1RB0RF_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6236_03 : ~halts (TM_from_str "1RB0RF_1LC---_1RG1RD_1LF1RE_1LE1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6236_04 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE0RD_1RB1LC_1RD0LD_1RG---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6236_05 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LB---_0LF0LF_1RG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_1RB---_0RF0RF_1LG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6236_06 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LB---_0LF0LG_1RG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_1RB---_0RF0RG_1LG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6236_07 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LB---_0LF0RC_1RG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_1RB---_0RF0LC_1LG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6236_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LB---_0LF0RG_1RG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_1RB---_0RF0LG_1LG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6236_09 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LB---_1RC0LF_1RG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_1RB---_1LC0RF_1LG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6236_10 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RA1LD_0LE0LF_0LB1LD_1RC0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0LA1RD_0RE0RF_0RB1RD_1LC0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6236_11 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RD0LC_0LE1LA_0LF1RG_1RE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0LD0RC_0RE1RA_0RF1LG_1LE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6236_12 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD1LC_0LE0LG_1LA1RE_1RD1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD1RC_0RE0RG_1RA1LE_1LD1LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6236_13 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD1LC_0LE0LG_1LA1RE_1RE1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD1RC_0RE0RG_1RA1LE_1LE1LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6236_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LG1RD_1RE0LE_0RC1LA_1RG0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
