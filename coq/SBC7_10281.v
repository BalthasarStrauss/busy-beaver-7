(* SBC7_10281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10281_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0RB---_1RF1RA_0LA0LG_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10281_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0RB---_1RF1RA_0LA0RG_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10281_02 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RG_0LE0RA_1LA1LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LG_0RE0LA_1RA1RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_10281_03 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RG_1LE0RA_0LA1RF_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LG_1RE0LA_0RA1LF_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10281_04 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10281_05 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LG_0RE0LA_1RF---_1LA0RC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RG_0LE0RA_1LF---_1RA0LC_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10281_06 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LG_0RE0LA_1RF---_1LA0RC_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RG_0LE0RA_1LF---_1RA0LC_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10281_07 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LG_0RE0LA_1RF---_1LA0RC_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RG_0LE0RA_1LF---_1RA0LC_0RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10281_08 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0RB_1LE1RA_0LG0LF_0LA---_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10281_09 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD1RF_1RE1LC_0LD---_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10281_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LC_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RC_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10281_11 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LD_1LE0RF_0LF0RC_0LA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RD_1RE0LF_0RF0LC_0RA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10281_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0RB_1RE1RA_1RF0LA_0LE---_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10281_13 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0RG_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0LG_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10281_14 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD1LE_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD1RE_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
