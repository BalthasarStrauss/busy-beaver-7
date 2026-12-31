(* SBC7_15102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15102_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15102_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF1RD_1LE0LE_1RA1LC_1LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15102_02 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF1RD_1LE0LF_1RA1LC_1LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15102_03 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0RD_0RB0RA_0RF---_1RD0LB_1LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15102_04 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RC1LD_1RB0LE_1LF0RA_1LD0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LC1RD_1LB0RE_1RF0LA_1RD0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15102_05 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RE1LD_1LB1LC_0RD0LF_0LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LE1RD_1RB1RC_0LD0RF_0RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15102_06 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15102_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF1LD_1LA0RF_1LD1RC_0RD0LA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15102_08 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF1LD_1RE1LD_---0RF_1RA1LB_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15102_09 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15102_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15102_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15102_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LD1LC_0LE0RA_1LA0RG_1RE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_0RD1RC_0RE0LA_1RA0LG_1LE---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15102_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LD1LC_0LE1RE_1LA0RG_1RE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_0RD1RC_0RE1LE_1RA0LG_1LE---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15102_14 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
