(* SBC7_3920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3920_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1LD_1RE---_1RF0RE_1LB1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3920_01 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD0RB_0LE0RG_1LF1RE_1RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3920_02 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RG_0LE0RA_1LC1LF_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD1LG_0RE0LA_1RC1RF_1RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3920_03 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD1RG_0LE0RA_1LC1LF_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD1LG_0RE0LA_1RC1RF_1RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_3920_04 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD---_1RE0LB_1RF0LA_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3920_05 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD1RA_1LE0RG_0RE0LA_1RD1RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3920_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD1RA_1RE0RG_1LA---_1RB0LD_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3920_07 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD1RF_1RE0RG_1LA---_1RB0LD_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3920_08 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RE_1LE0LA_0RA0RA_1LG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LE_1RE0RA_0LA0LA_1RG---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3920_09 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1LF0RD_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1RF0LD_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3920_10 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3920_11 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3920_12 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0LE_---1LE_0RG0RA_0LG0LB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0RE_---1RE_0LG0LA_0RG0RB_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3920_13 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RE_1RC0RB_1RD1RG_1LA0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3920_14 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RE_1RC0RB_1RD1RG_1LA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
