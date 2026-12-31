(* SBC7_12418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12418_00 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RF1LD_0LE0RA_1LC1LB_---0RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LF1RD_0RE0LA_1RC1RB_---0LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12418_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RF1LD_0LE1RB_1LC1LB_---0RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LF1RD_0RE1LB_1RC1RB_---0LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12418_02 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_0LE0RA_0LF1LB_1RG1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_0RE0LA_0RF1RB_1LG1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12418_03 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_0LE0RB_0LF1LB_1RG1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_0RE0LB_0RF1RB_1LG1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12418_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LA1LD_1LE---_1RF1LF_0LC0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0RA1RD_1RE---_1LF1RF_0RC0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12418_05 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LA1LD_1LE---_1RF1LF_0LC1RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0RA1RD_1RE---_1LF1RF_0RC1LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12418_06 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RB1LD_0RE1LC_---0RF_1RA0LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LB1RD_0LE1RC_---0LF_1LA0RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12418_07 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RB1LD_0RE1LG_---0RF_1RA0LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LB1RD_0LE1RG_---0LF_1LA0RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12418_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD1LD_0RE1LG_---0RF_1RA0LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD1RD_0LE1RG_---0LF_1LA0RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12418_09 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD1LD_1LE0LC_1LF0RF_1RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD1RD_1RE0RC_1RF0LF_1LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12418_10 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LB1LD_1RC0LE_0RF---_0LD0RG_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RB1RD_1LC0RE_0LF---_0RD0LG_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=011101 d1a=011 *)
Lemma sbc7_12418_11 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_1RG0RB_0LF---_1LD0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_1LG0LB_0RF---_1RD0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12418_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE1LD_1LE---_1RF1LF_0LC0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE1RD_1RE---_1LF1RF_0RC0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12418_13 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0RD_---1LE_0RE1RC_0LA1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF0LD_---1RE_0LE1LC_0RA1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12418_14 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0RD_0RE0LD_1RC---_0LA1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF0LD_0LE0RD_1LC---_0RA1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
