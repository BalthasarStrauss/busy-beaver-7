(* SBC7_4589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4589_00 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_0RB0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4589_01 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_1LB0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4589_02 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_1LD0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4589_03 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_1LD0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_4589_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1RD_0RB0RA_0LA0LB_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4589_05 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1RD_1LE---_0RC0LF_1RA0RB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4589_06 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1RD_1LE---_1RA0LF_1RA0RB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4589_07 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1RD_1LE0RC_0RC0LF_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4589_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1RD_1LE1RC_0RC0LF_1RA0LD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4589_09 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1RD_1LC1LE_---0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4589_10 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RD0RB_1LE0LD_1RA0LD_1RG---_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_4589_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RF1RD_1LE0RD_0LG0LF_1RA0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_4589_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RF1RD_1LE0RE_1LG0LF_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4589_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_0LF0RA_0RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_0RF0LA_0LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4589_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_0LF0RA_1LA---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_0RF0LA_1RA---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
