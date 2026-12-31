(* SBC7_10220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_00 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RA_0LF---_1RE0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RA_0LF---_1RG0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_02 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RA_0RF---_0LA1LG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RA_0RF---_0LA1RF_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RE_0RF---_0LA1RF_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1LE1RE_0RF---_0LA1RF_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10220_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1RE1RA_1RF0LA_0LE---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10220_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RF_1LE1RA_0LF---_0LA0RB_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10220_08 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_1LE0LE_1LF---_0LA1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_1RE0RE_1RF---_0RA1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10220_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_10220_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1LC_1LE1RB_1LF---_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1RC_1RE1LB_1RF---_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10220_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1LE_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1RE_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10220_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1LE_1LE1RB_0LF0LE_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1RE_1RE1LB_0RF0RE_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10220_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1LE_1LE1RB_0LF0LE_1LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1RE_1RE1LB_0RF0RE_1RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_10220_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1RB_1LE0RF_1LF---_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1LB_1RE0LF_1RF---_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.
