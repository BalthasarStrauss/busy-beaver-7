(* SBC7_2501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2501_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD1RD_0RE1RF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2501_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD1RD_0RE1RF_1LF1RG_0LA---_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2501_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1LA_1LE0LF_1LA0LA_0RC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1RA_1RE0RF_1RA0RA_0LC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2501_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1LA_1LE0LF_1LA0LE_0RC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1RA_1RE0RF_1RA0RE_0LC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2501_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1LA_1LE0RF_1LA0LE_1RB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1RA_1RE0LF_1RA0RE_1LB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2501_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1RD_1LE0LF_1LA0LE_0RC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1LD_1RE0RF_1RA0RE_0LC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2501_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1RD_1LE0RG_1LA0LF_1LA---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1LD_1RE0LG_1RA0RF_1RA---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2501_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0LD_1LA1RD_1RF0LD_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2501_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0LD_1LA1RD_1RF1RF_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2501_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA1LD_1RF1RA_1LD0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2501_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA1LD_1RF1RA_1LD0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2501_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA1LD_1RF1RA_1RD0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2501_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA1LD_1RF1RF_1RD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2501_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LA1RD_1RF1RD_1RA0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_2501_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LC1RD_1LA1LB_1RF1RA_1RG1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
