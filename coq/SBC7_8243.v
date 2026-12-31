(* SBC7_8243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8243_00 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE1RA_---0LB_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8243_01 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE1RA_---0LB_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_02 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0RA_0LE0RC_1RA0LA_1RG0RF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8243_03 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LE0RA_0LE---_1RA0LA_1RG0RF_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_04 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LE0RA_0LE---_1RA0LA_1RG0RF_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_05 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LE0RA_0LE---_1RA0LA_1RG0RF_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_06 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LE0RA_0LE---_1RA0LA_1RG0RF_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8243_07 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LG0RD_1RB1RE_1LA0RF_0LA1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0RG0LD_1LB1LE_1RA0LF_0RA1RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_08 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1RD_0LB0RE_1LF1RG_0LA---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1LD_0RB0LE_1RF1LG_0RA---_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8243_09 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LA1RC_0LE0LA_0RB0LG_0RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RA1LC_0RE0RA_0LB0RG_0LA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8243_10 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LD0LB_1RE0RA_1LB0RD_1LG0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RD0RB_1LE0LA_1RB0LD_1RG0RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8243_11 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG1RD_0LB0RE_1LF1RE_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG1LD_0RB0LE_1RF1LE_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8243_12 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG1RD_0LB0RE_1LF1RE_0LA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG1LD_0RB0LE_1RF1LE_0RA1LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8243_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RB0RA_0LE0LE_1LB1LG_0LD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1LB0LA_0RE0RE_1RB1RG_0RD1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8243_14 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RB0RA_0LE0RF_1LB1LG_0LD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1LB0LA_0RE0LF_1RB1RG_0RD1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
