(* SBC7_7954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7954_00 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA1LG_1RF---_1RG0RB_1LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7954_01 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA1LG_1RF---_1RG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7954_02 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA1RG_0RF0LF_1RA0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7954_03 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA1RG_0RF1LA_1RA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7954_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD---_1LE0RG_0LF0RB_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD---_1RE0LG_0RF0LB_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7954_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0LA_1LE0RG_1LF---_1RB0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0RA_1RE0LG_1RF---_1LB0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7954_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0LA_1LE0RG_1LF---_1RB0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0RA_1RE0LG_1RF---_1LB0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7954_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0LA_1LE0RG_1LF---_1RB0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0RA_1RE0LG_1RF---_1LB0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7954_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0LA_1LE0RG_1LF---_1RB0LE_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0RA_1RE0LG_1RF---_1LB0RE_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7954_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RE_1LE1RB_0RF0LD_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LE_1RE1LB_0LF0RD_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7954_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RF_1LE1RB_1LF---_0RG0LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LF_1RE1LB_1RF---_0LG0RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7954_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7954_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7954_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7954_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
