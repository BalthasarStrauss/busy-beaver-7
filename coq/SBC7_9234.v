(* SBC7_9234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9234_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD---_1LA1RG_0LD0LD_1RD0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9234_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD---_1LA1RG_0LD0LG_1RD0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9234_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0LE_1LA0RF_1LC1LG_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0RE_1RA0LF_1RC1RG_1LD1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9234_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0LG_1LA0LB_0LD0LG_1RB0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0RG_1RA0RB_0RD0RG_1LB0LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9234_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RB_1LA---_0LD0LF_0RG0LB_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9234_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RB_1LA---_0LD1RB_0RG0LB_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9234_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RB_1LA---_0LD1RB_0RG0LB_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9234_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RB_1LA---_0LD1RB_0RG0LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9234_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RB_1LA---_0LD1RB_0RG0LD_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RC_1LA0LC_1LC0LG_0RE1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LC_1RA0RC_1RC0RG_0LE1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RC_1LA0LC_1LC1RB_0RE1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LC_1RA0RC_1RC1LB_0LE1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RC_1LA0LG_1LC1RB_0RE1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LC_1RA0RG_1RC1LB_0LE1RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RC_1LA0LG_1LC1RB_0RE1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LC_1RA0RG_1RC1LB_0LE1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RE_1LA0LC_1LC0LG_0RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LE_1RA0RC_1RC0RG_0LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9234_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RE_1LA0LC_1LC0LG_1LB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LE_1RA0RC_1RC0RG_1RB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
