(* SBC7_11182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11182_00 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD0LC_1LE0RF_1RF1LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_11182_01 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11182_02 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD1LF_0RE0LD_1LF1RG_0LC0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11182_03 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LC1LD_1LA0LA_1RD0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11182_04 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LA0LD_0LG1LE_1LF0RF_1LA0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LE_1RA0RD_0RG1RE_1RF0LF_1RA0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11182_05 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1LD_1LA0LC_1RD0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11182_06 : ~halts (TM_from_str "1RB1RC_1RC0RF_0LD0RG_0LE1LD_1RE1RB_1RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11182_07 : ~halts (TM_from_str "1RB1RC_1RC0RF_0RD0RB_1LE1LG_0LF0RC_1RB0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11182_08 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_0RG0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_0LG0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11182_09 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_0RG1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_0LG1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11182_10 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_0LG1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11182_11 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_0RG1RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_0LG1LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11182_12 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_0RG1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_0LG1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_11182_13 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_1RG1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_1LG1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11182_14 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LA1LD_1LC0LE_1LD0RA_1RG1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RA1RD_1RC0RE_1RD0LA_1LG1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
