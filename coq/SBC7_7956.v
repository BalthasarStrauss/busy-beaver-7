(* SBC7_7956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7956_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7956_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA1LE_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA1RE_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7956_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA1LE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA1RE_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7956_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101000 d1a=1 *)
Lemma sbc7_7956_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA1RG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA1LG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7956_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD1LC_1LE0RG_0LF---_1LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD1RC_1RE0LG_0RF---_1RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7956_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD1RG_1LE1RB_0LF---_0LA0LC_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD1LG_1RE1LB_0RF---_0RA0RC_1RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101000 d1a=1 *)
Lemma sbc7_7956_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD1RG_1LE1RB_0LF---_0LA1LE_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD1LG_1RE1LB_0RF---_0RA1RE_1RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7956_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD0LE_0LA0RB_0RF---_1RG---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7956_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD0LE_0LA0RB_0RF---_1RG1RA_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
