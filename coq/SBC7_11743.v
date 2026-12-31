(* SBC7_11743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11743_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1RA1LG_0RF---_1RD0LC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11743_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1RA1LG_0RF---_1RD0LE_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11743_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1RA1LG_0RF---_1RD1RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11743_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11743_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11743_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11743_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11743_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11743_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11743_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1111 d1a=1 *)
Lemma sbc7_11743_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_0LE0LB_1LF0RA_1LG---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RD0RC_0RE0RB_1RF0LA_1RG---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11743_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_0RG0RD_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11743_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_0RG0RD_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11743_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_0RG0RD_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11743_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_0RG0RD_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.
