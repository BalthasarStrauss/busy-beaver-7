(* SBC7_7800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_00 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0RC0RF_0RG1RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_01 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0RC0RF_0RG1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_02 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0RC0RF_1RG1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_03 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0RC0RF_1RG1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_04 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_1RB0RF_---1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7800_05 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LF0LD_1RE---_0RF1LA_1RG0LE_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_0RF0RD_1LE---_0LF1RA_1LG0RE_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_06 : ~halts (TM_from_str "1RB1LC_1LC1LF_0RD0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7800_07 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RA0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7800_08 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RD1LC_0RE1RE_0RF0RD_0RG0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7800_09 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF0LD_1LE0RA_1LC0LG_---0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF0RD_1RE0LA_1RC0RG_---0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7800_10 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF0LD_1LE0RA_1LC0LG_---0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF0RD_1RE0LA_1RC0RG_---0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7800_11 : ~halts (TM_from_str "1RB1LC_1LC1LG_0LF1RD_0RC1RE_0RF0RB_1LA0RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7800_12 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RD0RA_1LE1RC_---0LF_1LG1LB_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RG_1LD0LA_1RE1LC_---0RF_1RG1RB_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7800_13 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RD0RA_1LE1RC_---0LF_1LG1LB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RG_1LD0LA_1RE1LC_---0RF_1RG1RB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=011110 d1a=01111 *)
Lemma sbc7_7800_14 : ~halts (TM_from_str "1RB1LC_1LC1RA_0LG1RD_0LE0RE_0RF0LD_1RG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;1;1;1;1] [1;0;0] 15000%N. Qed.
