(* SBC7_770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_770_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LF_1LF0LB_0RG0LA_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_0RE0RF_1RF0RB_0LG0RA_0LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_770_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LF_1LF1LB_0RG0LA_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_0RE0RF_1RF1RB_0LG0RA_0LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_770_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LF_1LF1LD_0RG0LA_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_0RE0RF_1RF1RD_0LG0RA_0LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_770_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LG_1RF1RA_0LF0RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_0RE0RG_1LF1LA_0RF0LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_770_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0RE1RC_1LF0LE_0LG0LB_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_0LE1LC_1RF0RE_0RG0RB_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_770_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LA_1LF0RG_1LA0RC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RA_1RF0LG_1RA0LC_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_770_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LG_0LF0RG_1LA1LD_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RG_0RF0LG_1RA1RD_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_770_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LG_1LF0RG_1LA0RC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RG_1RF0LG_1RA0LC_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_770_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE1RC_0LF0LB_0RA0RA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE1LC_0RF0RB_0LA0LA_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_770_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE1RC_0LF0LB_0RA0RE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE1LC_0RF0RB_0LA0LE_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_770_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE1RC_0LF0LB_1RE0RA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE1LC_0RF0RB_1LE0LA_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_770_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE1RC_0LF0LB_1RE1LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE1LC_0RF0RB_1LE1RF_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_770_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1RE0LC_0LF1RE_1RA0RA_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_770_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_0LE1LC_1RF1LB_0RB1RD_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_0RE1RC_1LF1RB_0LB1LD_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_770_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE0LC_0LF0RA_1RA1LD_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
