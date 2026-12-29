(* SBC7_5516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5516_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE1RB_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_01 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA0RG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_02 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA0RG_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_03 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA0RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_04 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA1RG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_05 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA1RG_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5516_06 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_1LB0LE_0RF---_1RA1RG_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5516_07 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5516_08 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5516_09 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF0RD_0LE0RG_1RC1LD_1LD1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5516_10 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE0LC_1LF0LB_1RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE0RC_1RF0RB_1LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5516_11 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE0LG_1LF0LB_1RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE0RG_1RF0RB_1LA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5516_12 : ~halts (TM_from_str "1RB0RD_0LC0RD_0LF0RD_1RE1LB_1LF0RD_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LD_0RF0LD_1LE1RB_1RF0LD_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_5516_13 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_0RG0RF_0RD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_0LG0LF_0LD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_5516_14 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_0RG0RF_0RD1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_0LG0LF_0LD1LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
