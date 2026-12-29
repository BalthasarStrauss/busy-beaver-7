(* SBC7_7390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7390_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LF_1RE---_1RA0RC_1LG1RF_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7390_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LF_1RE---_1RA0RC_1LG1RF_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7390_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LG_1RE---_1RF0RC_1RB0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7390_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LE_1RE0LB_1LC0RF_0RG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RE_1LE0RB_1RC0LF_0LG1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7390_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LE_1RE0LB_1LC0RF_1RG1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RE_1LE0RB_1RC0LF_1LG1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7390_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RA1RB_0RE---_1RF0LF_0LG0RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7390_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB---_1LE1RG_1LF0LE_0RA0LD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB---_1RE1LG_1RF0RE_0LA0RD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7390_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB---_1LE1RG_1LF0LE_1RB0LD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB---_1RE1LG_1RF0RE_1LB0RD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7390_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RA_0LF1LG_1RD0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LA_0RF1RG_1LD0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7390_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RA_0LF1LG_1RD1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LA_0RF1RG_1LD1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7390_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RA_0LF1LG_1RE1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LA_0RF1RG_1LE1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7390_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RA_1LC1RF_---0RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LA_1RC1LF_---0LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7390_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RA_1LF1LG_1LG1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LA_1RF1RG_1RG1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7390_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE0RF_1LC0LF_1RB1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE0LF_1RC0RF_1LB1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7390_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
