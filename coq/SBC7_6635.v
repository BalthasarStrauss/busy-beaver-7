(* SBC7_6635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6635_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RF0LF_0LB1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_6635_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RF_1LE1LE_0LF1LB_1RA0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6635_02 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RF_1LE1LE_0LF1LB_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6635_03 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RF_1LE1LE_0LF1LB_1RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6635_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6635_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1LD_0RE0LE_1LF0LF_1LA1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1RD_0LE0RE_1RF0RF_1RA1RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6635_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6635_07 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1RD_---1LE_1LG1LF_0RA0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1LD_---1RE_1RG1RF_0LA0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_08 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD---_1LE---_1LG1LF_0RA0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD---_1RE---_1RG1RF_0LA0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_09 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD---_1LE0LF_1LF1LD_1RA0LE_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD---_1RE0RF_1RF1RD_1LA0RE_1LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_10 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD---_1LE0LF_1LF1LD_1RA0LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD---_1RE0RF_1RF1RD_1LA0RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_11 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0LE_1LA1LF_0RC0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE0RE_1RA1RF_0LC0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_12 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0LE_1LA1LF_0RD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE0RE_1RA1RF_0LD0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6635_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LF_1LE0LE_1LA1LF_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RF_1RE0RE_1RA1RF_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6635_14 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE---_0RA1LF_0RG1LA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
