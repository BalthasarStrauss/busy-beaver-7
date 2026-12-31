(* SBC7_20348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20348_00 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LD1RC_1RF0RE_1LB1RF_1LE1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20348_01 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LD1RC_1RF0RE_1LB1RF_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20348_02 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LD1RC_1RF0RE_1LB1RF_1RA1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20348_03 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LE1LD_1LB---_1RF0RA_1LC0RA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1RE1RD_1RB---_1LF0LA_1RC0LA_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20348_04 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LF1LD_1RE1LG_1RA1RF_0RE0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_05 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB0LE_0RA---_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB0RE_0LA---_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_06 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB1LF_0RA---_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB1RF_0LA---_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_07 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB1RB_0RA---_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB1LB_0LA---_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_08 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB1RB_0RA---_0RG0RC_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB1LB_0LA---_0LG0LC_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_09 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB1RD_0RA---_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB1LD_0LA---_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20348_10 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB1RD_0RA---_0RG0RC_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB1LD_0LA---_0LG0LC_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20348_11 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE0LD_0RC1LF_1LD0LA_0LD1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RG_1LE0RD_0LC1RF_1RD0RA_0RD1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20348_12 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LC0LD_0LE1RC_1RF1LC_1RA---_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20348_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_20348_14 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0RC_1LE0RB_1RC0LF_1LD0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.
