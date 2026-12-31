(* SBC7_15106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15106_00 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE0LF_0LC0LG_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE0RF_0RC0RG_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15106_01 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE0LF_0RB0LG_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE0RF_0LB0RG_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15106_02 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE0LF_0RD0LG_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE0RF_0LD0RG_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15106_03 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE1LF_0RB0LG_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE1RF_0LB0RG_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_15106_04 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LD1LB_1RE1LA_0RF---_0RA0LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_0RD1RB_1LE1RA_0LF---_0LA0RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15106_05 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA0LD_1RE0LE_0RF0LE_1LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15106_06 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA0LD_1RE0LE_0RF0LG_1LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15106_07 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA0LD_1RE0LE_0RF1RA_1LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15106_08 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RF1LD_0LE0RA_1RC0LC_1RB1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15106_09 : ~halts (TM_from_str "1RB0RG_0LC1LC_1RA1LD_0RE1RF_0RA0LF_1LC0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15106_10 : ~halts (TM_from_str "1RB0RG_0LC1LD_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15106_11 : ~halts (TM_from_str "1RB0RG_0LC1LD_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15106_12 : ~halts (TM_from_str "1RB0RG_0LC1LD_0LE0RD_1LC0RF_1RA0LA_1RB1RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15106_13 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1LA_0RC1LE_0LF1LD_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1RA_0LC1RE_0RF1RD_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15106_14 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1LA_1LE0RB_0LF1LD_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1RA_1RE0LB_0RF1RD_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
